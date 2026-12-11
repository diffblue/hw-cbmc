/-
Module: Proofs — the headline theorem

`translate_correct`: every automaton that `translate` returns fulfils the
Spot contract of `SpotContract/Options.lean` for its options.  When
`translate` returns an error (a construction exceeding `stateLimit`
states) nothing is claimed; `ltl2tgba` then reports the error.
-/

import Ltl2tgba.Impl.Pipeline
import Ltl2tgba.Proof.TableauComplete
import Ltl2tgba.Proof.Complete
import Ltl2tgba.Proof.Prune
import Ltl2tgba.Proof.Bisim
import Ltl2tgba.Proof.Sim
import Ltl2tgba.Proof.SimPrune
import Ltl2tgba.Proof.Acc
import Ltl2tgba.Proof.ValRed
import Ltl2tgba.Proof.XPush

namespace Ltl2tgba

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- What holds of the automaton after each stage of the pipeline. -/
structure Stage (A : GAut) (L : IWord → Prop) : Prop where
  lang : ∀ w, A.Accepts w ↔ L w
  wf : A.WF

/-! ## The liveness test -/

/-- The correct liveness test (not computable). -/
noncomputable def liveIdeal (r : NSere) : Bool := @decide (Live r) (Classical.propDecidable _)

theorem liveIdeal_iff (r : NSere) : liveIdeal r = true ↔ Live r := by
  unfold liveIdeal; exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem liveExec_eq (q : NSere) (h : q.isLive.isSome = true) : liveExec q = liveIdeal q := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  have hi := isLive_some q b hb
  unfold liveExec
  rw [hb, Option.getD_some]
  cases b
  · have : ¬ Live q := fun hl => by have := hi.mpr hl; cases this
    exact (Bool.eq_false_iff.mpr fun h => this ((liveIdeal_iff q).mp h)).symm
  · exact ((liveIdeal_iff q).mpr (hi.mp rfl)).symm

theorem flatMap_congr' {α β : Type} (f g : α → List β) :
    ∀ l : List α, (∀ x, x ∈ l → f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
        flatMap_congr' f g l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem filterMap_congr' {α β : Type} (f g : α → Option β) :
    ∀ l : List α, (∀ x, x ∈ l → f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.filterMap_cons, h x (List.mem_cons_self ..),
        filterMap_congr' f g l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- `expand` reads the liveness test only on the formula's queries. -/
theorem expand_congr (L1 L2 : NSere → Bool) (ma : Bool) :
    ∀ g : Nnf, (∀ q, q ∈ queries g → L1 q = L2 q) → expand L1 ma g = expand L2 ma g
  | .tt, _ | .ff, _ | .lit _ _, _ | .next _, _ => rfl
  | .and a b, h | .or a b, h | .U a b, h | .R a b, h => by
      have ha := expand_congr L1 L2 ma a (fun q hq => h q (List.mem_append_left _ hq))
      have hb := expand_congr L1 L2 ma b (fun q hq => h q (List.mem_append_right _ hq))
      simp only [expand, ha, hb]
  | .econcat m r f, h => by
      have hf := expand_congr L1 L2 ma f (fun q hq => h q (List.mem_append_right _ hq))
      have hr : ∀ x, x ∈ r.pd → L1 x.2 = L2 x.2 :=
        fun x hx => h x.2 (List.mem_append_left _ (List.mem_map_of_mem hx))
      simp only [expand, hf]
      exact flatMap_congr' _ _ _ fun x hx => by rw [hr x hx]
  | .uconcat r f, h => by
      have hf := expand_congr L1 L2 ma f (fun q hq => h q (List.mem_append_right _ hq))
      have hr : ∀ x, x ∈ r.pd → L1 x.2 = L2 x.2 :=
        fun x hx => h x.2 (List.mem_append_left _ (List.mem_map_of_mem hx))
      simp only [expand, hf]
      have key : ∀ (xs : List (Bdd × NSere)) (acc : List Choice), (∀ x, x ∈ xs → L1 x.2 = L2 x.2) →
          xs.foldl (fun acc x => product acc (⟨x.1.not, [], []⟩ ::
            product [⟨x.1, if L1 x.2 then [.uconcat x.2 f] else [], []⟩]
              (if x.2.nullable then expand L2 ma f else [⟨.tt, [], []⟩]))) acc =
          xs.foldl (fun acc x => product acc (⟨x.1.not, [], []⟩ ::
            product [⟨x.1, if L2 x.2 then [.uconcat x.2 f] else [], []⟩]
              (if x.2.nullable then expand L2 ma f else [⟨.tt, [], []⟩]))) acc := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons y ys ih =>
            intro acc hxs
            simp only [List.foldl_cons]
            rw [hxs y (List.mem_cons_self ..)]
            exact ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      exact key r.pd _ hr
  | .closure r, h => by
      have hr : ∀ x, x ∈ r.pd → L1 x.2 = L2 x.2 :=
        fun x hx => h x.2 (List.mem_map_of_mem hx)
      simp only [expand]
      exact filterMap_congr' _ _ _ fun x hx => by rw [hr x hx]
  | .nclosure m r, h => by
      have hr : ∀ x, x ∈ r.pd → L1 x.2 = L2 x.2 :=
        fun x hx => h x.2 (List.mem_map_of_mem hx)
      simp only [expand]
      have key : ∀ (xs : List (Bdd × NSere)) (acc : List Choice), (∀ x, x ∈ xs → L1 x.2 = L2 x.2) →
          xs.foldl (fun acc x => product acc (⟨x.1.not, [], []⟩ ::
            (if x.2.nullable then [] else if L1 x.2 then [⟨x.1, [.nclosure (m || ma) x.2], []⟩]
             else [⟨x.1, [], []⟩]))) acc =
          xs.foldl (fun acc x => product acc (⟨x.1.not, [], []⟩ ::
            (if x.2.nullable then [] else if L2 x.2 then [⟨x.1, [.nclosure (m || ma) x.2], []⟩]
             else [⟨x.1, [], []⟩]))) acc := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons y ys ih =>
            intro acc hxs
            simp only [List.foldl_cons]
            rw [hxs y (List.mem_cons_self ..)]
            exact ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      exact key r.pd _ hr

/-- `fexpand` reads the liveness test only on the formula's queries. -/
theorem fexpand_congr (tbl : List Nnf) (L1 L2 : NSere → Bool) (ma : Bool) (ctx : Bdd) :
    ∀ g : Nnf, (∀ q, q ∈ queries g → L1 q = L2 q) →
      fexpand tbl L1 ma ctx g = fexpand tbl L2 ma ctx g
  | .tt, _ | .ff, _ | .lit _ _, _ | .next _, _ => rfl
  | .and a b, h | .or a b, h | .U a b, h | .R a b, h => by
      have ha := fexpand_congr tbl L1 L2 ma ctx a (fun q hq => h q (List.mem_append_left _ hq))
      have hb := fexpand_congr tbl L1 L2 ma ctx b (fun q hq => h q (List.mem_append_right _ hq))
      simp only [fexpand, ha, hb]
  | .econcat m r f, h | .uconcat r f, h | .closure r, h | .nclosure m r, h => by
      simp only [fexpand, expand_congr L1 L2 ma _ h]

theorem succs_congr (L1 L2 : NSere → Bool) (Y : List Nnf)
    (h : ∀ g, g ∈ Y → ∀ q, q ∈ queries g → L1 q = L2 q) : succs L1 Y = succs L2 Y := by
  have key : ∀ (l : List Nnf) (acc : List IChoice) (tbl : List Nnf) (ma : Bool),
      (∀ g, g ∈ l → ∀ q, q ∈ queries g → L1 q = L2 q) →
      l.foldl (succStep tbl L1 ma) acc = l.foldl (succStep tbl L2 ma) acc := by
    intro l
    induction l with
    | nil => intro _ _ _ _; rw [List.foldl_nil, List.foldl_nil]
    | cons g gs ih =>
        intro acc tbl ma hl
        rw [List.foldl_cons, List.foldl_cons]
        have hs : succStep tbl L1 ma acc g = succStep tbl L2 ma acc g := by
          unfold succStep
          rw [fexpand_congr tbl L1 L2 ma _ g (hl g (List.mem_cons_self ..))]
        rw [hs]
        exact ih _ tbl ma (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
  have hraw : succsRaw L1 Y = succsRaw L2 Y := key Y _ _ _ h
  rw [succs_eq, succs_eq, hraw]

/-! ## No marks in the translated formula -/

theorem noMark_mk {f : Nnf} (h : ∀ g, g ∈ Nnf.subs f → g.isMarked = false) : NoMark f := h

theorem noMark_bin {a b : Nnf} (ha : NoMark a) (hb : NoMark b) (k : Nnf → Nnf → Nnf)
    (hk : ∀ g, g ∈ Nnf.subs (k a b) → g = k a b ∨ g ∈ Nnf.subs a ∨ g ∈ Nnf.subs b)
    (hkm : (k a b).isMarked = false) : NoMark (k a b) := by
  intro g hg
  rcases hk g hg with rfl | h | h
  · exact hkm
  · exact ha g h
  · exact hb g h

theorem noMark_mkAnd {a b : Nnf} (ha : NoMark a) (hb : NoMark b) : NoMark (Nnf.mkAnd a b) := by
  unfold Nnf.mkAnd
  split <;> (try split) <;> first
    | exact ha | exact hb | (intro g hg; simp [Nnf.subs] at hg; subst hg; rfl)
    | (apply noMark_bin ha hb Nnf.and _ rfl; intro g hg; simp only [Nnf.subs, List.mem_cons,
        List.mem_append] at hg; exact hg)

theorem noMark_mkOr {a b : Nnf} (ha : NoMark a) (hb : NoMark b) : NoMark (Nnf.mkOr a b) := by
  unfold Nnf.mkOr
  split <;> (try split) <;> first
    | exact ha | exact hb | (intro g hg; simp [Nnf.subs] at hg; subst hg; rfl)
    | (apply noMark_bin ha hb Nnf.or _ rfl; intro g hg; simp only [Nnf.subs, List.mem_cons,
        List.mem_append] at hg; exact hg)

theorem noMark_mkNext {a : Nnf} (ha : NoMark a) : NoMark (Nnf.mkNext a) := by
  unfold Nnf.mkNext
  split
  · intro g hg; simp [Nnf.subs] at hg; subst hg; rfl
  · intro g hg; simp [Nnf.subs] at hg; subst hg; rfl
  · intro g hg
    simp only [Nnf.subs, List.mem_cons] at hg
    rcases hg with rfl | hg
    · rfl
    · exact ha g hg

theorem noMark_tt : NoMark .tt := by intro g hg; simp [Nnf.subs] at hg; subst hg; rfl

theorem noMark_mkUntil {a b : Nnf} (ha : NoMark a) (hb : NoMark b) : NoMark (Nnf.mkUntil a b) := by
  unfold Nnf.mkUntil
  split
  · exact noMark_tt
  · intro g hg; simp [Nnf.subs] at hg; subst hg; rfl
  · exact hb
  · exact hb
  · apply noMark_bin ha hb Nnf.U _ rfl
    intro g hg; simp only [Nnf.subs, List.mem_cons, List.mem_append] at hg; exact hg

theorem noMark_mkRelease {a b : Nnf} (ha : NoMark a) (hb : NoMark b) :
    NoMark (Nnf.mkRelease a b) := by
  unfold Nnf.mkRelease
  split
  · exact noMark_tt
  · intro g hg; simp [Nnf.subs] at hg; subst hg; rfl
  · exact hb
  · exact hb
  · apply noMark_bin ha hb Nnf.R _ rfl
    intro g hg; simp only [Nnf.subs, List.mem_cons, List.mem_append] at hg; exact hg

theorem noMark_toNnf (aps : List String) : ∀ (φ : LTL) (pos : Bool), NoMark (toNnf aps pos φ) := by
  intro φ
  induction φ with
  | tt | ff => intro pos; cases pos <;> exact (by intro g hg; simp [toNnf, Nnf.subs] at hg; subst hg; rfl)
  | ap p => intro pos; intro g hg; simp [toNnf, Nnf.subs] at hg; subst hg; rfl
  | not a ih => intro pos; exact ih _
  | next a ih | strongNext a ih => intro pos; exact noMark_mkNext (ih pos)
  | eventually a ih | always a ih =>
      intro pos; cases pos
      · first | exact noMark_mkRelease (by intro g hg; simp [Nnf.subs] at hg; subst hg; rfl) (ih _)
              | exact noMark_mkUntil noMark_tt (ih _)
      · first | exact noMark_mkUntil noMark_tt (ih _)
              | exact noMark_mkRelease (by intro g hg; simp [Nnf.subs] at hg; subst hg; rfl) (ih _)
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb =>
      intro pos; cases pos <;> simp only [toNnf, Bool.false_eq_true, ite_false, ite_true] <;>
        first | exact noMark_mkAnd (iha _) (ihb _) | exact noMark_mkOr (iha _) (ihb _)
  | xor a b iha ihb | equiv a b iha ihb =>
      intro pos; cases pos <;> simp only [toNnf, Bool.false_eq_true, ite_false, ite_true] <;>
        exact noMark_mkOr (noMark_mkAnd (iha _) (ihb _)) (noMark_mkAnd (iha _) (ihb _))
  | U a b iha ihb | R a b iha ihb =>
      intro pos; cases pos <;> simp only [toNnf, Bool.false_eq_true, ite_false, ite_true] <;>
        first | exact noMark_mkUntil (iha _) (ihb _) | exact noMark_mkRelease (iha _) (ihb _)
  | W a b iha ihb =>
      intro pos; cases pos <;> simp only [toNnf, Bool.false_eq_true, ite_false, ite_true]
      · exact noMark_mkUntil (ihb _) (noMark_mkAnd (iha _) (ihb _))
      · exact noMark_mkRelease (ihb _) (noMark_mkOr (iha _) (ihb _))
  | M a b iha ihb =>
      intro pos; cases pos <;> simp only [toNnf, Bool.false_eq_true, ite_false, ite_true]
      · exact noMark_mkRelease (ihb _) (noMark_mkOr (iha _) (ihb _))
      · exact noMark_mkUntil (ihb _) (noMark_mkAnd (iha _) (ihb _))
  | closure r =>
      intro pos; cases pos <;> (intro g hg; simp [toNnf, Nnf.subs] at hg; subst hg; rfl)
  | econcat r f ih | uconcat r f ih =>
      intro pos; cases pos <;> simp only [toNnf, Bool.false_eq_true, ite_false, ite_true] <;>
        (intro g hg
         simp only [Nnf.subs, List.mem_cons] at hg
         rcases hg with rfl | hg
         · rfl
         · exact ih _ g hg)

/-! ## No marks after moving `X` outwards -/

theorem noMark_and {a b : Nnf} (h : NoMark (.and a b)) : NoMark a ∧ NoMark b :=
  ⟨fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_left _ hg)),
   fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))⟩

theorem noMark_or {a b : Nnf} (h : NoMark (.or a b)) : NoMark a ∧ NoMark b :=
  ⟨fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_left _ hg)),
   fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))⟩

theorem noMark_U {a b : Nnf} (h : NoMark (.U a b)) : NoMark a ∧ NoMark b :=
  ⟨fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_left _ hg)),
   fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))⟩

theorem noMark_R {a b : Nnf} (h : NoMark (.R a b)) : NoMark a ∧ NoMark b :=
  ⟨fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_left _ hg)),
   fun g hg => h g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))⟩

theorem noMark_next {a : Nnf} (h : NoMark (.next a)) : NoMark a :=
  fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem noMark_ff : NoMark .ff := by intro g hg; simp [Nnf.subs] at hg; subst hg; rfl

theorem noMark_unX {f g : Nnf} (h : Nnf.unX f = some g) (hf : NoMark f) : NoMark g := by
  cases f <;> simp only [Nnf.unX, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact noMark_tt
  · exact noMark_ff
  · exact noMark_next hf

theorem noMark_xAnd {a b : Nnf} (ha : NoMark a) (hb : NoMark b) : NoMark (Nnf.xAnd a b) := by
  unfold Nnf.xAnd
  split
  · exact noMark_mkNext (noMark_mkAnd (noMark_next ha) (noMark_next hb))
  · exact noMark_mkAnd ha hb

theorem noMark_xOr {a b : Nnf} (ha : NoMark a) (hb : NoMark b) : NoMark (Nnf.xOr a b) := by
  unfold Nnf.xOr
  split
  · exact noMark_mkNext (noMark_mkOr (noMark_next ha) (noMark_next hb))
  · exact noMark_mkOr ha hb

theorem noMark_xNext {a : Nnf} (ha : NoMark a) : NoMark (Nnf.xNext a) := by
  unfold Nnf.xNext
  split
  · exact ha
  · exact noMark_mkNext ha

theorem noMark_untilX {a b : Nnf} (ha : NoMark a) (hb : NoMark b) :
    NoMark (Nnf.untilX a b) := by
  unfold Nnf.untilX
  split
  · split
    · rename_i hxa hxb
      exact noMark_mkNext (noMark_mkUntil (noMark_unX hxa ha) (noMark_unX hxb hb))
    · split
      · split
        · exact noMark_mkNext (noMark_mkUntil ha (noMark_next hb))
        · exact noMark_mkUntil ha hb
      · exact noMark_mkUntil ha hb
  · exact noMark_mkUntil ha hb

theorem noMark_releaseX {a b : Nnf} (ha : NoMark a) (hb : NoMark b) :
    NoMark (Nnf.releaseX a b) := by
  unfold Nnf.releaseX
  split
  · split
    · rename_i hxa hxb
      exact noMark_mkNext (noMark_mkRelease (noMark_unX hxa ha) (noMark_unX hxb hb))
    · split
      · split
        · exact noMark_mkNext (noMark_mkRelease ha (noMark_next hb))
        · exact noMark_mkRelease ha hb
      · exact noMark_mkRelease ha hb
  · exact noMark_mkRelease ha hb

theorem noMark_xUntil {a b : Nnf} (ha : NoMark a) (hb : NoMark b) :
    NoMark (Nnf.xUntil a b) := by
  unfold Nnf.xUntil
  split
  · exact hb
  · split
    · exact noMark_mkUntil noMark_tt (noMark_U hb).2
    · split
      · exact noMark_mkAnd (noMark_and hb).1 (noMark_and hb).2
      · exact noMark_untilX ha hb
    · exact noMark_untilX ha hb

theorem noMark_xRelease {a b : Nnf} (ha : NoMark a) (hb : NoMark b) :
    NoMark (Nnf.xRelease a b) := by
  unfold Nnf.xRelease
  split
  · exact hb
  · split
    · exact noMark_mkRelease noMark_ff (noMark_R hb).2
    · split
      · exact noMark_mkOr (noMark_or hb).1 (noMark_or hb).2
      · exact noMark_releaseX ha hb
    · exact noMark_releaseX ha hb

theorem noMark_pass : ∀ f : Nnf, NoMark f → NoMark (Nnf.pass f) := by
  intro f
  induction f with
  | tt | ff | lit _ _ | closure _ | nclosure _ _ => intro h; exact h
  | and a b iha ihb =>
      intro h; exact noMark_xAnd (iha (noMark_and h).1) (ihb (noMark_and h).2)
  | or a b iha ihb =>
      intro h; exact noMark_xOr (iha (noMark_or h).1) (ihb (noMark_or h).2)
  | next a ih => intro h; exact noMark_xNext (ih (noMark_next h))
  | U a b iha ihb =>
      intro h; exact noMark_xUntil (iha (noMark_U h).1) (ihb (noMark_U h).2)
  | R a b iha ihb =>
      intro h; exact noMark_xRelease (iha (noMark_R h).1) (ihb (noMark_R h).2)
  | econcat m r f ih =>
      intro h g hg
      simp only [Nnf.pass, Nnf.subs, List.mem_cons] at hg
      rcases hg with rfl | hg
      · cases m
        · rfl
        · exact absurd (h _ (List.mem_cons_self ..)) (by simp [Nnf.isMarked])
      · exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) g hg
  | uconcat r f ih =>
      intro h g hg
      simp only [Nnf.pass, Nnf.subs, List.mem_cons] at hg
      rcases hg with rfl | hg
      · rfl
      · exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) g hg

theorem noMark_passIter : ∀ (n : Nat) (f : Nnf), NoMark f → NoMark (Nnf.passIter n f)
  | 0, _, h => h
  | n + 1, f, h => by
      simp only [Nnf.passIter]
      split
      · exact h
      · exact noMark_passIter n _ (noMark_pass f h)

theorem noMark_xpush {f : Nnf} (h : NoMark f) : NoMark (xpush f) :=
  noMark_passIter xpushFuel f h

/-! ## The tableau stage -/

theorem tableau_stage (ψ : Nnf) (hψ : NoMark ψ) (sts : Array (List Nnf)) (A : GAut)
    (h : explore (tableauSAut liveExec ψ (untilsOf ψ) (hasSereEv ψ)) stateLimit false =
      .ok (sts, A))
    (hlive : livenessDecided sts = true) :
    Stage A (fun w => Nnf.Sat w 0 ψ) ∧ A.stateBased = false := by
  obtain ⟨hf, hsb⟩ := explore_facts _ _ _ sts A h
  -- on the explored states the executable and the ideal liveness tests agree
  have hagree : ∀ (q : Nat) (Y : List Nnf), sts[q]? = some Y →
      succs liveExec Y = succs liveIdeal Y := by
    intro q Y hY
    apply succs_congr
    intro g hg q' hq'
    apply liveExec_eq
    have hmem : Y ∈ sts.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hY
    have := (Array.all_eq_true_iff_forall_mem.mp hlive) Y (Array.mem_toList_iff.mp hmem)
    exact List.all_eq_true.mp (List.all_eq_true.mp this g hg) q' hq'
  have hf' : ExploreFacts (tableauSAut liveIdeal ψ (untilsOf ψ) (hasSereEv ψ)) sts A :=
    ⟨hf.start, hf.init, hf.size, hf.marksSize, hf.numSets, hf.marks, fun q Y hY => by
      have := hf.edges q Y hY
      simp only [tableauSAut] at this ⊢
      rw [← hagree q Y hY]; exact this⟩
  refine ⟨⟨fun w => (facts_accepts _ sts A hf' w).trans
    (tableau_correct liveIdeal liveIdeal_iff ψ hψ w), ?_⟩, hsb⟩
  refine explore_wf _ _ _ sts A h ?_ (fun _ _ hm => absurd hm List.not_mem_nil)
    (fun hb => absurd hb (by simp)) (fun _ _ => rfl)
  intro s x hx m hm
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  simp only [tableauSAut]
  rcases (mem_choiceMarks _ _ _ _).mp hm with hm | ⟨hb, _, rfl⟩
  · have := marksOf_lt _ _ _ hm; omega
  · simp [hb]

/-- The Spot contract holds for every result of `translate`. -/
theorem translate_correct (o : Options) (φ : LTL) (A : Aut) (h : translate o φ = .ok A) :
    Fulfils o φ A := by
  unfold translate at h
  simp only at h
  generalize hφ' : o.input φ = φ' at h
  generalize haps : collectAps [] φ' = aps at h
  have hψm := noMark_xpush (noMark_toNnf aps φ' true)
  generalize hψ : xpush (toNnf aps true φ') = ψ at h hψm
  obtain ⟨⟨sts, A0⟩, h0, hr1⟩ := except_bind_ok h
  simp only at hr1
  obtain ⟨A0', hcl, h⟩ := except_bind_ok hr1
  have hlive : livenessDecided sts = true := by
    unfold checkLive at hcl; split at hcl
    · assumption
    · cases hcl
  have hA0 : A0 = A0' := by
    unfold checkLive at hcl; simp only [hlive, ite_true, Except.ok.injEq] at hcl; exact hcl
  rw [hA0] at h0
  obtain ⟨s0, sb0⟩ := tableau_stage ψ hψm sts A0' h0 hlive
  -- stage 1: merged edges, useless states removed
  have s1m : Stage (mergeParallel A0') (fun w => Nnf.Sat w 0 ψ) :=
    ⟨fun w => (mergeParallel_accepts A0' w).trans (s0.lang w), mergeParallel_wf A0' s0.wf⟩
  obtain ⟨A1', h1p, h⟩ := except_bind_ok h
  obtain ⟨p1l, p1w, _, p1b⟩ := prune_spec _ stateLimit A1' s1m.wf h1p
  obtain ⟨A1'', h1b, h⟩ := except_bind_ok h
  obtain ⟨b1l, b1w, _, b1b⟩ := bisim_spec _ stateLimit A1'' p1w h1b
  obtain ⟨A1s, h1s, h⟩ := except_bind_ok h
  obtain ⟨c1l, c1w, _, c1b⟩ := simReduce_spec _ stateLimit A1s b1w h1s
  obtain ⟨a1l, d1w', _, a1b⟩ := cleanAcc_spec A1s c1w
  obtain ⟨A1c, h1c, h⟩ := except_bind_ok h
  obtain ⟨d1l, d1w, _, d1b⟩ := bisim_spec _ stateLimit A1c d1w' h1c
  obtain ⟨e1l, e1w, _, e1b⟩ := simPrune_spec A1c d1w
  obtain ⟨A1e, h1e, h⟩ := except_bind_ok h
  obtain ⟨f1l, f1w, _, f1b⟩ := prune_spec _ stateLimit A1e e1w h1e
  obtain ⟨A1, h1f, h⟩ := except_bind_ok h
  obtain ⟨g1l, g1w, _, g1b⟩ := simReduce_spec _ stateLimit A1 f1w h1f
  obtain ⟨v1l, v1w, _, v1b⟩ := valRed_spec A1 g1w
  have s1 : Stage (valRed A1) (fun w => Nnf.Sat w 0 ψ) :=
    ⟨fun w => (v1l w).trans ((g1l w).trans ((f1l w).trans ((e1l w).trans ((d1l w).trans
      ((a1l w).trans ((c1l w).trans ((b1l w).trans ((p1l w).trans (s1m.lang w))))))))), v1w⟩
  have sb1 : (valRed A1).stateBased = false :=
    v1b.trans (g1b.trans (f1b.trans (e1b.trans (d1b.trans (a1b.trans (c1b.trans (b1b.trans
      (p1b.trans sb0))))))))
  -- stage 2: Büchi
  obtain ⟨A2', h2, h⟩ := except_bind_ok h
  have st2' : Stage A2' (fun w => Nnf.Sat w 0 ψ) ∧ A2'.stateBased = false ∧
      (o.buchi = true → A2'.numSets = 1) := by
    unfold buchiStage at h2
    split at h2
    · rename_i hb
      obtain ⟨l, n, wf, sb⟩ := toBuchi_spec _ stateLimit A2' s1.wf sb1 h2
      exact ⟨⟨fun w => (l w).trans (s1.lang w), wf⟩, sb, fun _ => n⟩
    · rename_i hb
      cases h2
      exact ⟨s1, sb1, fun h => absurd h hb⟩
  obtain ⟨A2'', h2p, h⟩ := except_bind_ok h
  obtain ⟨p2l, p2w, p2n, p2b⟩ := prune_spec _ stateLimit A2'' st2'.1.wf h2p
  obtain ⟨A2''', h2b, h⟩ := except_bind_ok h
  obtain ⟨b2l, b2w, b2n, b2b⟩ := bisim_spec _ stateLimit A2''' p2w h2b
  obtain ⟨A2s, h2s, h⟩ := except_bind_ok h
  obtain ⟨c2l, c2w, c2n, c2b⟩ := simReduce_spec _ stateLimit A2s b2w h2s
  obtain ⟨a2l, a2w, a2n, a2b⟩ := cleanAcc_spec A2s c2w
  obtain ⟨A2c, h2c, h⟩ := except_bind_ok h
  obtain ⟨d2l, d2w, d2n, d2b⟩ := bisim_spec _ stateLimit A2c a2w h2c
  obtain ⟨e2l, e2w, e2n, e2b⟩ := simPrune_spec A2c d2w
  obtain ⟨A2e, h2e, h⟩ := except_bind_ok h
  obtain ⟨f2l, f2w, f2n, f2b⟩ := prune_spec _ stateLimit A2e e2w h2e
  obtain ⟨A2, h2f, h⟩ := except_bind_ok h
  obtain ⟨g2l, g2w, g2n, g2b⟩ := simReduce_spec _ stateLimit A2 f2w h2f
  obtain ⟨v2l, v2w, v2n, v2b⟩ := valRed_spec A2 g2w
  have st2 : Stage (valRed A2) (fun w => Nnf.Sat w 0 ψ) ∧ (valRed A2).stateBased = false ∧
      (o.buchi = true → (valRed A2).numSets = 1) :=
    ⟨⟨fun w => (v2l w).trans ((g2l w).trans ((f2l w).trans ((e2l w).trans ((d2l w).trans
      ((a2l w).trans ((c2l w).trans ((b2l w).trans ((p2l w).trans (st2'.1.lang w))))))))), v2w⟩,
     v2b.trans (g2b.trans (f2b.trans (e2b.trans (d2b.trans (a2b.trans (c2b.trans (b2b.trans
      (p2b.trans st2'.2.1)))))))),
     fun hb => v2n.trans (g2n.trans (f2n.trans (e2n.trans (d2n.trans (a2n (c2n.trans (b2n.trans
      (p2n.trans (st2'.2.2 hb)))))))))⟩
  -- stage 3: state-based acceptance
  obtain ⟨A3, h3, h⟩ := except_bind_ok h
  have st3' : Stage A3 (fun w => Nnf.Sat w 0 ψ) ∧ (o.stateBased = true → A3.stateBased = true) ∧
      (o.buchi = true → A3.numSets = 1) := by
    unfold stateBasedStage at h3
    split at h3
    · obtain ⟨l, n, wf, sb⟩ := toStateBased_spec _ stateLimit A3 st2.1.wf st2.2.1 h3
      exact ⟨⟨fun w => (l w).trans (st2.1.lang w), wf⟩, fun _ => sb,
        fun hb => n.trans (st2.2.2 hb)⟩
    · rename_i hsb
      cases h3
      exact ⟨st2.1, fun h => absurd h hsb, st2.2.2⟩
  -- validated merging again on the state-based automaton
  have st3 : Stage (valRedStage o A3) (fun w => Nnf.Sat w 0 ψ) ∧
      (o.stateBased = true → (valRedStage o A3).stateBased = true) ∧
      (o.buchi = true → (valRedStage o A3).numSets = 1) := by
    unfold valRedStage
    split
    · obtain ⟨l, wf, n, sb⟩ := valRed_spec A3 st3'.1.wf
      exact ⟨⟨fun w => (l w).trans (st3'.1.lang w), wf⟩, fun h => sb.trans (st3'.2.1 h),
        fun hb => n.trans (st3'.2.2 hb)⟩
    · exact st3'
  -- stage 4: completion
  simp only [pure, Except.pure] at h
  cases h
  let A4 := completeStage o (valRedStage o A3)
  have st4 : Stage A4 (fun w => Nnf.Sat w 0 ψ) ∧ (o.stateBased = true → A4.stateBased = true) ∧
      (o.buchi = true → A4.numSets = 1) ∧ (o.complete = true → A4.Complete) := by
    by_cases hc : o.complete = true
    · obtain ⟨l, wf, c, sb, n⟩ := complete_spec (valRedStage o A3) st3.1.wf
      simp only [A4, completeStage, hc, ite_true]
      exact ⟨⟨fun w => (l w).trans (st3.1.lang w), wf⟩, fun h => sb.trans (st3.2.1 h),
        fun hb => (n (by rw [st3.2.2 hb]; omega)).trans (st3.2.2 hb), fun _ => c⟩
    · simp only [A4, completeStage, hc, Bool.false_eq_true, ite_false]
      exact ⟨st3.1, st3.2.1, st3.2.2, fun h => h.elim⟩
  -- the HOA automaton
  have hocc : ∀ p, LTL.Occurs p φ' → p ∈ aps := fun p hp => haps ▸ collectAps_complete [] φ' p hp
  refine ⟨toAut_wf aps A4 st4.1.wf, fun w => ?_, fun hb => st4.2.2.1 hb,
    fun hs => st4.2.1 hs, fun hc => toAut_complete aps A4 (st4.2.2.2 hc)⟩
  rw [toAut_accepts, st4.1.lang, ← hψ, xpush_sat, toNnf_correct aps w φ' hocc, ← hφ']
  simp [polSat, Models]

end Ltl2tgba
