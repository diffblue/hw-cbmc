/-
Module: Proofs — the headline theorem

`translate_correct`: every automaton that `translate` returns fulfils the
Spot contract of `SpotContract/Options.lean` for its options.
`translateWith_correct` says the same for every implementation tuning
(`Tuning`, set by our own options such as `--redirect-sinks`), which the
executable uses.  When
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
import Ltl2tgba.Proof.RevSim
import Ltl2tgba.Proof.XPush
import Ltl2tgba.Proof.Simplify
import Ltl2tgba.Proof.Split
import Ltl2tgba.Proof.RevPrune
import Ltl2tgba.Proof.Wdba
import Ltl2tgba.Proof.Merge
import Ltl2tgba.Proof.RamseyCert
import Ltl2tgba.Proof.Det
import Ltl2tgba.Proof.Generic
import Ltl2tgba.Proof.Parity
import Ltl2tgba.Proof.Monitor
import Ltl2tgba.Proof.PSafra

namespace Ltl2tgba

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
      rw [List.filter_congr (fun x hx => by rw [hr x hx])]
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
      rw [List.filter_congr (fun x hx => by rw [hr x hx])]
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

theorem noMark_simplify {f : Nnf} (h : NoMark f) : NoMark (simplify f) := by
  unfold simplify
  simp only
  split
  · exact h
  · rename_i hm
    intro g hg
    cases hg' : g.isMarked
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨g, hg, hg'⟩) hm

/-! ## The tableau stage -/

theorem tableau_stage (ψ : Nnf) (hψ : NoMark ψ) (sts : Array (List Nnf)) (A : GAut) (limit : Nat)
    (h : explore (tableauSAut liveExec ψ (untilsOf ψ) (hasSereEv ψ)) limit false =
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
      simp only [tableauSAut, succsFast_eq] at this ⊢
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

/-! ## The reductions -/

/-- The reductions keep the language, well-formedness, having exactly one
acceptance set, and the kind of acceptance. -/
theorem reduce_spec (keep : Bool) (A B : GAut) (hwf : A.WF) (h : reduce keep A = .ok B) :
    (∀ w, B.Accepts w ↔ A.Accepts w) ∧ B.WF ∧ (A.numSets = 1 → B.numSets = 1) ∧
      B.stateBased = A.stateBased := by
  unfold reduce at h
  obtain ⟨A1, h1, h⟩ := except_bind_ok h
  obtain ⟨pl, pw, pn, pb⟩ := prune_spec _ stateLimit A1 hwf h1
  obtain ⟨A2, h2, h⟩ := except_bind_ok h
  obtain ⟨bl, bw, bn, bb⟩ := bisim_spec _ stateLimit A2 pw h2
  obtain ⟨A3, h3, h⟩ := except_bind_ok h
  obtain ⟨cl, cw, cn, cb⟩ := simReduce_spec _ stateLimit A3 bw h3
  obtain ⟨al, aw, an, ab⟩ := cleanAcc_spec A3 cw
  obtain ⟨A4, h4, h⟩ := except_bind_ok h
  obtain ⟨dl, dw, dn, db⟩ := bisim_spec _ stateLimit A4 aw h4
  obtain ⟨el, ew, en, eb⟩ := simPrune_spec A4 dw
  obtain ⟨A5, h5, h⟩ := except_bind_ok h
  obtain ⟨fl, fw, fn, fb⟩ := prune_spec _ stateLimit A5 ew h5
  obtain ⟨A6, h6, h⟩ := except_bind_ok h
  obtain ⟨gl, gw, gn, gb⟩ := simReduce_spec _ stateLimit A6 fw h6
  obtain ⟨vl, vw, vn, vb⟩ := valRed_spec A6 gw
  obtain ⟨sl, sw, sn, sb⟩ := simIter_spec stateLimit keep simIterFuel _ vw
  simp only [pure, Except.pure] at h
  cases h
  exact ⟨fun w => (sl w).trans ((vl w).trans ((gl w).trans ((fl w).trans ((el w).trans
      ((dl w).trans ((al w).trans ((cl w).trans ((bl w).trans (pl w))))))))), sw,
    fun hn => sn.trans (vn.trans (gn.trans (fn.trans (en.trans (dn.trans (an (cn.trans
      (bn.trans (pn.trans hn))))))))),
    sb.trans (vb.trans (gb.trans (fb.trans (eb.trans (db.trans (ab.trans (cb.trans
      (bb.trans pb))))))))⟩

/-! ## The generalized Büchi automaton -/

theorem coreN_spec (keep : Bool) (ψ : Nnf) (A : GAut) (n : Nat) (h : coreN keep ψ = .ok (A, n)) :
    Stage A (fun w => Nnf.Sat w 0 ψ) ∧ A.stateBased = false := by
  unfold coreN at h
  split at h
  · rename_i hm
    have hψm : NoMark ψ := noMark_mk fun g hg => by
      have := List.all_eq_true.mp hm g hg
      simpa using this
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
    obtain ⟨s0, sb0⟩ := tableau_stage ψ hψm sts A0' stateLimit h0 hlive
    have s1m : Stage (mergeParallel A0') (fun w => Nnf.Sat w 0 ψ) :=
      ⟨fun w => (mergeParallel_accepts A0' w).trans (s0.lang w), mergeParallel_wf A0' s0.wf⟩
    obtain ⟨A1, h1, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨r1l, r1w, _, r1b⟩ := reduce_spec _ _ A1 s1m.wf h1
    exact ⟨⟨fun w => (r1l w).trans (s1m.lang w), r1w⟩, r1b.trans sb0⟩
  · cases h

theorem core_spec (keep : Bool) (ψ : Nnf) (A : GAut) (h : core keep ψ = .ok A) :
    Stage A (fun w => Nnf.Sat w 0 ψ) ∧ A.stateBased = false := by
  unfold core at h
  obtain ⟨⟨A', n⟩, h1, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact coreN_spec keep ψ A' n h1

theorem gfCand_spec (keep : Bool) (ψ : Nnf) (B : GAut) (h : gfCand keep ψ = .ok (some B)) :
    Stage B (fun w => Nnf.Sat w 0 ψ) ∧ B.stateBased = false := by
  unfold gfCand at h
  split at h
  · rename_i b
    split at h
    · rename_i f hf
      obtain ⟨A, hA, h⟩ := except_bind_ok h
      obtain ⟨sA, sbA⟩ := core_spec keep f A hA
      split at h
      · rename_i t ht
        obtain ⟨m, hok⟩ := Split.gfCheck_spec A t ht
        obtain ⟨B', hB', h⟩ := except_bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        have hwf := Split.gfAut_wf A t sA.wf
        obtain ⟨rl, rw, _, rb⟩ := reduce_spec _ _ _ hwf hB'
        obtain ⟨⟨h', rfl⟩, hnest⟩ := Split.nestF_spec _ _ hf
        have hsh : ∀ w p, A.Accepts (shift w p) ↔ Nnf.Sat w p (.U .tt h') := fun w p => by
          rw [sA.lang, sat_shift, Nat.add_zero]
        refine ⟨⟨fun w => (rl w).trans ?_, rw⟩, rb⟩
        rw [Split.sat_G]
        have hb : (∀ j, 0 ≤ j → Nnf.Sat w j b) ↔ ∀ p, Nnf.Sat w p (.U .tt h') := by
          rw [← hnest w]
          constructor
          · intro hall p c hc; exact (Nnf.sat_andLeaves w p b).mpr (hall p (Nat.zero_le _)) c hc
          · intro hall j _; exact (Nnf.sat_andLeaves w j b).mp (hall j)
        rw [hb]
        constructor
        · intro hacc p
          obtain ⟨p', hp', hA'⟩ := Split.gf_sound A t m _ hok w hacc p
          obtain ⟨j, hj, hh⟩ := (Split.sat_F w p' h').mp ((hsh w p').mp hA')
          exact (Split.sat_F w p h').mpr ⟨j, by omega, hh⟩
        · intro hall
          exact Split.gf_complete A t m _ hok sA.wf w fun p => (hsh w p).mpr (hall p)
      · simp [pure, Except.pure] at h
    · simp at h
  · simp at h

theorem fewerStates_cases (A B : GAut) : fewerStates A B = A ∨ fewerStates A B = B := by
  unfold fewerStates; split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- What every part of a split satisfies. -/
def PartOk (f : Nnf) (A : GAut) : Prop := Stage A (fun w => Nnf.Sat w 0 f) ∧ A.stateBased = false

theorem susp_shift {l : List Nnf} (hs : ∀ f ∈ l, Nnf.isSusp f = true) (w : IWord) (p : Nat) :
    (∀ f ∈ l, Nnf.Sat (shift w p) 0 f) ↔ ∀ f ∈ l, Nnf.Sat w 0 f := by
  constructor
  · intro h f hf
    have := (sat_shift w p f 0).mp (h f hf)
    exact (Nnf.isSusp_sat (hs f hf) w 0 (p + 0)).mpr this
  · intro h f hf
    exact (sat_shift w p f 0).mpr ((Nnf.isSusp_sat (hs f hf) w 0 (p + 0)).mp (h f hf))

theorem prodList_spec (keep : Bool) (tr : Nnf → Except String GAut) (susp : Bool) :
    ∀ (l : List Nnf) (r : Option GAut), (∀ f ∈ l, ∀ A, tr f = .ok A → PartOk f A) →
      (susp = true → ∀ f ∈ l, Nnf.isSusp f = true) → prodList keep tr susp l = .ok r →
      (r = none → l = []) ∧ ∀ P, r = some P →
        Stage P (fun w => ∀ f ∈ l, Nnf.Sat w 0 f) ∧ P.stateBased = false
  | [], r, _, _, h => by
      simp only [prodList, Except.ok.injEq] at h; subst h
      exact ⟨fun _ => rfl, fun P hP => by cases hP⟩
  | f :: fs, r, htr, hs, h => by
      simp only [prodList] at h
      obtain ⟨A, hA, h⟩ := except_bind_ok h
      obtain ⟨sA, sbA⟩ := htr f (List.mem_cons_self ..) A hA
      obtain ⟨r', hr', h⟩ := except_bind_ok h
      obtain ⟨hnil, ih⟩ := prodList_spec keep tr susp fs r' (fun g hg => htr g (List.mem_cons_of_mem _ hg))
        (fun h g hg => hs h g (List.mem_cons_of_mem _ hg)) hr'
      refine ⟨fun hn => ?_, fun P hP => ?_⟩
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; cases hn
        · obtain ⟨_, _, h⟩ := except_bind_ok h
          obtain ⟨_, _, h⟩ := except_bind_ok h
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; cases hn
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          cases hP
          have := hnil rfl
          subst this
          exact ⟨⟨fun w => by simp [sA.lang w], sA.wf⟩, sbA⟩
        · rename_i _ B
          obtain ⟨sB, sbB⟩ := ih B rfl
          obtain ⟨Q, hQ, h⟩ := except_bind_ok h
          obtain ⟨R, hR, h⟩ := except_bind_ok h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hRP : R = P := Option.some.inj hP
          subst hRP
          have hsusp : susp = true → ∀ w p, B.Accepts (shift w p) ↔ B.Accepts w := by
            intro hsu w p
            rw [sB.lang, sB.lang]
            exact susp_shift (fun g hg => hs hsu g (List.mem_cons_of_mem _ hg)) w p
          obtain ⟨pl, pw, pb⟩ := Split.product_spec susp A B stateLimit Q sA.wf sbA sB.wf sbB hsusp hQ
          obtain ⟨rl, rw, _, rb⟩ := reduce_spec _ Q R pw hR
          refine ⟨⟨fun w => ?_, rw⟩, rb.trans pb⟩
          rw [rl, pl, sA.lang, sB.lang]
          simp

theorem tgbaOf_spec (o : Options) : ∀ (n : Nat) (gf : Bool) (ψ : Nnf) (A : GAut),
    tgbaOf o gf n ψ = .ok A → PartOk ψ A
  | 0, gf, ψ, A, h => core_spec _ ψ A h
  | n + 1, gf, ψ, A, h => by
      simp only [tgbaOf] at h
      split at h
      · rename_i ps su hplan
        obtain ⟨hsem, hsusp⟩ := Split.plan_spec _ _ _ _ hplan
        obtain ⟨S, hS, h⟩ := except_bind_ok h
        obtain ⟨P, hP, h⟩ := except_bind_ok h
        have ih := fun f (_ : f ∈ su) B hB => tgbaOf_spec o n true f B hB
        have ih' := fun f (_ : f ∈ ps) B hB => tgbaOf_spec o n true f B hB
        obtain ⟨_, sS⟩ := prodList_spec _ _ true su S ih (fun _ => hsusp) hS
        obtain ⟨pnil, sP⟩ := prodList_spec _ _ false ps P ih' (fun h => by cases h) hP
        cases S with
        | none => exact core_spec _ ψ A h
        | some S' =>
          obtain ⟨sS', sbS⟩ := sS S' rfl
          cases P with
          | some P' =>
            simp only at h
            obtain ⟨sP', sbP⟩ := sP P' rfl
            obtain ⟨Q, hQ, h⟩ := except_bind_ok h
            have hsh : true = true → ∀ w p, S'.Accepts (shift w p) ↔ S'.Accepts w := by
              intro _ w p; rw [sS'.lang, sS'.lang]; exact susp_shift hsusp w p
            obtain ⟨pl, pw, pb⟩ := Split.product_spec true P' S' stateLimit Q sP'.wf sbP sS'.wf sbS
              hsh hQ
            obtain ⟨rl, rw, _, rb⟩ := reduce_spec _ Q A pw h
            refine ⟨⟨fun w => ?_, rw⟩, rb.trans pb⟩
            rw [rl, pl, sP'.lang, sS'.lang, hsem]
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            have := pnil rfl
            subst this
            refine ⟨⟨fun w => ?_, sS'.wf⟩, sbS⟩
            rw [sS'.lang, hsem]
            simp
      · obtain ⟨A0, hA0, h⟩ := except_bind_ok h
        have s0 := core_spec _ ψ A0 hA0
        split at h
        · obtain ⟨r, hr, h⟩ := except_bind_ok h
          split at h
          · rename_i _ B
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            rcases fewerStates_cases A0 B with h | h <;> rw [h]
            · exact s0
            · exact gfCand_spec _ ψ B hr
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h; exact s0
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h; exact s0

/-! ## The stages after the generalized Büchi automaton -/

/-- What the Spot contract asks of the explicit automaton. -/
def Final (o : Options) (A : GAut) (L : IWord → Prop) : Prop :=
  Stage A L ∧ (o.stateBased = true → A.stateBased = true) ∧
    (o.buchi = true → A.numSets = 1) ∧ (o.complete = true → A.Complete)

theorem finish_spec (o : Options) (A1 A : GAut) (L : IWord → Prop) (s1 : Stage A1 L)
    (sb1 : A1.stateBased = false) (h : finish o A1 = .ok A) : Final o A L := by
  unfold finish at h
  -- stage 2: Büchi
  obtain ⟨A2', h2, h⟩ := except_bind_ok h
  have st2' : Stage A2' L ∧ A2'.stateBased = false ∧ (o.buchi = true → A2'.numSets = 1) := by
    unfold buchiStage at h2
    split at h2
    · obtain ⟨l, n, wf, sb⟩ := toBuchi_spec _ stateLimit A2' s1.wf sb1 h2
      exact ⟨⟨fun w => (l w).trans (s1.lang w), wf⟩, sb, fun _ => n⟩
    · rename_i hb
      cases h2
      exact ⟨s1, sb1, fun h => absurd h hb⟩
  -- the reductions again, unless the Büchi stage changed nothing
  obtain ⟨A2, h2r, h⟩ := except_bind_ok h
  have st2 : Stage A2 L ∧ A2.stateBased = false ∧ (o.buchi = true → A2.numSets = 1) := by
    unfold reduceAgain at h2r
    split at h2r
    · obtain ⟨l, wf, n, sb⟩ := reduce_spec _ _ A2 st2'.1.wf h2r
      exact ⟨⟨fun w => (l w).trans (st2'.1.lang w), wf⟩, sb.trans st2'.2.1,
        fun hb => n (st2'.2.2 hb)⟩
    · cases h2r
      exact st2'
  -- stage 3: state-based acceptance
  obtain ⟨A3, h3, h⟩ := except_bind_ok h
  have st3' : Stage A3 L ∧ (o.stateBased = true → A3.stateBased = true) ∧
      (o.buchi = true → A3.numSets = 1) := by
    unfold stateBasedStage at h3
    split at h3
    · obtain ⟨l, n, wf, sb⟩ := toStateBased_spec _ stateLimit A3 st2.1.wf st2.2.1 h3
      exact ⟨⟨fun w => (l w).trans (st2.1.lang w), wf⟩, fun _ => sb,
        fun hb => n.trans (st2.2.2 hb)⟩
    · rename_i hsb
      cases h3
      exact ⟨st2.1, fun h => absurd h hsb, st2.2.2⟩
  -- the reductions again on the state-based automaton
  obtain ⟨A3r, h3r, h⟩ := except_bind_ok h
  have st3 : Stage A3r L ∧
      (o.stateBased = true → A3r.stateBased = true) ∧
      (o.buchi = true → A3r.numSets = 1) := by
    unfold sbReduceStage at h3r
    split at h3r
    · split at h3r
      · obtain ⟨l, wf, n, sb⟩ := reduce_spec _ _ A3r st3'.1.wf h3r
        exact ⟨⟨fun w => (l w).trans (st3'.1.lang w), wf⟩,
          fun hs => sb.trans (st3'.2.1 hs), fun hb => n (st3'.2.2 hb)⟩
      · cases h3r
        obtain ⟨l, wf, n, sb⟩ := valRed_spec A3 st3'.1.wf
        obtain ⟨l', wf', n', sb'⟩ := revIter_spec stateLimit revIterFuel (valRed A3) wf
        exact ⟨⟨fun w => (l' w).trans ((l w).trans (st3'.1.lang w)), wf'⟩,
          fun h => sb'.trans (sb.trans (st3'.2.1 h)), fun hb => n'.trans (n.trans (st3'.2.2 hb))⟩
    · cases h3r
      exact st3'
  -- stage 4: completion
  simp only [pure, Except.pure] at h
  cases h
  by_cases hc : o.complete = true
  · obtain ⟨l, wf, c, sb, n⟩ := complete_spec A3r st3.1.wf
    simp only [completeStage, hc, ite_true]
    exact ⟨⟨fun w => (l w).trans (st3.1.lang w), wf⟩, fun h => sb.trans (st3.2.1 h),
      fun hb => (n (by rw [st3.2.2 hb]; omega)).trans (st3.2.2 hb), fun _ => c⟩
  · simp only [completeStage, hc, Bool.false_eq_true, ite_false]
    exact ⟨st3.1, st3.2.1, st3.2.2, fun h => absurd h hc⟩

theorem fewerStates_final (o : Options) (A B : GAut) (L : IWord → Prop) (hA : Final o A L)
    (hB : Final o B L) : Final o (fewerStates A B) L := by
  rcases fewerStates_cases A B with h | h <;> rw [h]
  · exact hA
  · exact hB

theorem withGF_spec (o : Options) (ψ : Nnf) (A A' : GAut)
    (hA : Final o A (fun w => Nnf.Sat w 0 ψ)) (h : withGF o ψ A = .ok A') :
    Final o A' (fun w => Nnf.Sat w 0 ψ) := by
  unfold withGF at h
  obtain ⟨r, hr, h⟩ := except_bind_ok h
  split at h
  · rename_i _ B
    obtain ⟨C, hC, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨sB, sbB⟩ := gfCand_spec _ ψ B hr
    exact fewerStates_final o A C _ hA (finish_spec o B C _ sB sbB hC)
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hA

/-- The tableau automaton accepts the models of its formula. -/
theorem tableauAut_spec (aps : List String) (φ : LTL) (pos : Bool) (limit : Nat) (A : GAut)
    (n : Nat × Bool) (h : tableauAut aps φ pos limit = .ok (A, n)) :
    Stage A (fun w => Nnf.Sat w 0 (xpush (simplify (xpush (toNnf aps pos φ))))) ∧
      A.stateBased = false := by
  unfold tableauAut at h
  simp only at h
  have hψm := noMark_xpush (noMark_simplify (noMark_xpush (noMark_toNnf aps φ pos)))
  generalize xpush (simplify (xpush (toNnf aps pos φ))) = ψ at h hψm ⊢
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
  obtain ⟨s0, sb0⟩ := tableau_stage ψ hψm sts A0' limit h0 hlive
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨⟨fun w => (mergeParallel_accepts A0' w).trans (s0.lang w), mergeParallel_wf A0' s0.wf⟩, sb0⟩

/-- The language of the reduced tableau automaton, on the words of `aps`. -/
theorem front_lang (aps : List String) (φ : LTL) (pos : Bool)
    (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (w : Word) :
    Nnf.Sat (indexWord aps w) 0 (xpush (simplify (xpush (toNnf aps pos φ)))) ↔
      polSat w 0 φ pos := by
  rw [xpush_sat, simplify_sat, xpush_sat, toNnf_correct aps w φ hocc]

/-- What the output of each option must satisfy, before conversion to HOA. -/
structure Good (o : Options) (A : GAut) : Prop where
  wf : A.WF
  sb : o.stateBased = true → A.stateBased = true
  buchi : o.buchi = true → A.numSets = 1
  complete : o.complete = true → A.Complete

/-- The generalized Büchi automaton of `front` accepts the models of `ψ`. -/
theorem front_spec (o : Options) (ψ : Nnf) (A : GAut) (n : Nat) (h : front o ψ = .ok (A, n)) :
    Stage A (fun w => Nnf.Sat w 0 ψ) ∧ A.stateBased = false := by
  unfold front at h
  split at h
  · obtain ⟨A', h1, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact tgbaOf_spec o splitDepth false ψ A' h1
  · exact coreN_spec _ ψ A n h

/-- What `Final` asks, in the form of the WDBA stage. -/
theorem final_good (o : Options) (A : GAut) (L : IWord → Prop) (h : Final o A L) : Good o A :=
  ⟨h.1.wf, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The WDBA stage keeps the language on the words of `aps` and the
options: either it returns `R`, or a candidate that was validated against
the automata of `φ` and of `¬φ`. -/
theorem wdbaStage_spec (o : Options) (aps : List String) (φ : LTL) (A1 : GAut) (n : Nat)
    (ob : Bool) (R : GAut)
    (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps)
    (hA1 : ∀ w : Word, A1.Accepts (indexWord aps w) ↔ Models φ w)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R) :
    (∀ w : Word, (wdbaStage o aps φ A1 n ob R).Accepts (indexWord aps w) ↔ Models φ w) ∧
      Good o (wdbaStage o aps φ A1 n ob R) := by
  unfold wdbaStage
  generalize wdbaEffort _ n _ = eff
  obtain ⟨ml, pl, sb, nl⟩ := eff
  dsimp only
  split
  · exact ⟨hR, gR⟩
  · rename_i M _
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨_, hsb⟩, _⟩, _⟩, hin⟩ := hc
      obtain ⟨mw, mn, mincl⟩ := inclIn_sound A1 M hin
      split
      · rename_i An _ _ hAn
        split
        · rename_i hd
          obtain ⟨sAn, _⟩ := tableauAut_spec aps φ false _ An _ hAn
          have hlang : ∀ w : Word, M.Accepts (indexWord aps w) ↔ Models φ w := by
            intro w
            constructor
            · intro hM
              apply Classical.byContradiction
              intro hn
              have : An.Accepts (indexWord aps w) := by
                rw [sAn.lang, front_lang aps φ false hocc w]
                simpa [polSat, Models] using hn
              exact disjoint_sound M An hd _ hM this
            · intro hm
              exact mincl _ ((hA1 w).mpr hm)
          have hsbM : o.stateBased = true → M.stateBased = true := by
            intro hs; simpa [hs] using hsb
          by_cases hc : o.complete = true
          · obtain ⟨l, wf, c, sb, n⟩ := complete_spec M mw
            simp only [completeStage, hc, ite_true]
            exact ⟨fun w => (l _).trans (hlang w), ⟨wf, fun h => sb.trans (hsbM h),
              fun _ => (n (by omega)).trans mn, fun _ => c⟩⟩
          · simp only [completeStage, hc, Bool.false_eq_true, ite_false]
            exact ⟨hlang, ⟨mw, hsbM, fun _ => mn, fun h => absurd h hc⟩⟩
        · exact ⟨hR, gR⟩
      · exact ⟨hR, gR⟩
    · exact ⟨hR, gR⟩

/-- The automaton of the negation accepts the words of `aps` that are not
models of `φ`. -/
theorem negAut_spec (aps : List String) (φ : LTL) (n : Nat) (An : GAut)
    (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (h : negAut aps φ n = .ok An) (w : Word) :
    An.Accepts (indexWord aps w) ↔ ¬ Models φ w := by
  unfold negAut at h
  obtain ⟨⟨T, _, _⟩, hT, h⟩ := except_bind_ok h
  obtain ⟨sT, _⟩ := tableauAut_spec aps φ false _ T _ hT
  have hTl : T.Accepts (indexWord aps w) ↔ ¬ Models φ w := by
    rw [sT.lang, front_lang aps φ false hocc w]
    simp [polSat, Models]
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h; exact hTl

/-- The merging stage keeps the language on the words of `aps` and the
options, for any classes: the quotient accepts every word of `R`, and the
words of `aps` it accepts are models of `φ` when its product with the
automaton `An` of `¬φ` is empty. -/
theorem mergeWith_spec (o : Options) (aps : List String) (φ : LTL) (R An : GAut)
    (σ : Array Nat) (mem : Array (List Nat))
    (hAn : ∀ w : Word, An.Accepts (indexWord aps w) ↔ ¬ Models φ w)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R) :
    (∀ w : Word, (mergeWith o R An σ mem).Accepts (indexWord aps w) ↔ Models φ w) ∧
      Good o (mergeWith o R An σ mem) ∧ (mergeWith o R An σ mem).stateBased = R.stateBased := by
  unfold mergeWith
  split
  · rename_i hm
    split
    · rename_i Q hQ
      obtain ⟨qincl, qw, qn, qsb⟩ := Merge.quotient_spec R σ mem Q gR.wf hm hQ
      dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have hlang : ∀ w : Word, Q.Accepts (indexWord aps w) ↔ Models φ w := by
          intro w
          constructor
          · intro hQw
            apply Classical.byContradiction
            intro hn
            exact disjoint_sound Q An hc.2 _ hQw ((hAn w).mpr hn)
          · intro hm
            exact qincl _ ((hR w).mpr hm)
        by_cases hco : o.complete = true
        · obtain ⟨l, wf, c, sb, n⟩ := complete_spec Q qw
          simp only [completeStage, hco, ite_true]
          exact ⟨fun w => (l _).trans (hlang w), ⟨wf, fun h => sb.trans (qsb.trans (gR.sb h)),
            fun hb => (n (by rw [qn, gR.buchi hb]; omega)).trans (qn.trans (gR.buchi hb)),
            fun _ => c⟩, sb.trans qsb⟩
        · simp only [completeStage, hco, Bool.false_eq_true, ite_false]
          exact ⟨hlang, ⟨qw, fun h => qsb.trans (gR.sb h), fun hb => qn.trans (gR.buchi hb),
            fun h => absurd h hco⟩, qsb⟩
      · exact ⟨hR, gR, rfl⟩
    · exact ⟨hR, gR, rfl⟩
  · exact ⟨hR, gR, rfl⟩

/-- The greedy merging keeps the language on the words of `aps`, the
options and the kind of acceptance. -/
theorem greedyWith_spec (o : Options) (aps : List String) (φ : LTL)
    (An R : GAut) (hAn : ∀ w : Word, An.Accepts (indexWord aps w) ↔ ¬ Models φ w)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R) :
    (∀ w : Word, (greedyWith o An R).Accepts (indexWord aps w) ↔ Models φ w) ∧
      Good o (greedyWith o An R) ∧ (greedyWith o An R).stateBased = R.stateBased := by
  unfold greedyWith
  split
  · exact mergeWith_spec o aps φ R An _ _ hAn hR gR
  · exact ⟨hR, gR, rfl⟩

theorem negFor_spec (aps : List String) (φ : LTL) (n : Nat) (go : Bool) (An : GAut)
    (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (h : negFor aps φ n go = some An) (w : Word) :
    An.Accepts (indexWord aps w) ↔ ¬ Models φ w := by
  unfold negFor at h
  split at h
  · cases hn : negAut aps φ n with
    | error e => rw [hn] at h; cases h
    | ok B =>
        rw [hn] at h
        have hB : B = An := Option.some.inj h
        subst hB
        exact negAut_spec aps φ n B hocc hn w
  · cases h

/-- Greedy merging when the automaton of the negation is available. -/
theorem greedyOpt_spec (o : Options) (aps : List String) (φ : LTL)
    (An : Option GAut) (R : GAut)
    (hAn : ∀ B, An = some B → ∀ w : Word, B.Accepts (indexWord aps w) ↔ ¬ Models φ w)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R) :
    (∀ w : Word, (greedyOpt o An R).Accepts (indexWord aps w) ↔ Models φ w) ∧
      Good o (greedyOpt o An R) ∧ (greedyOpt o An R).stateBased = R.stateBased := by
  cases An with
  | none => exact ⟨hR, gR, rfl⟩
  | some B => exact greedyWith_spec o aps φ B R (hAn B rfl) hR gR

/-- A redirected candidate that passes the checks keeps the language on the
words of `aps` and the options: its product with the automaton `An` of
`¬φ` is empty, so it accepts only models of `φ`, and a Ramsey certificate
shows that it accepts every word of `R`; the reductions and the completion
keep that. -/
theorem redirectWith_spec (o : Options) (aps : List String) (φ : LTL) (R An C D : GAut) (n : Nat)
    (hAn : ∀ w : Word, An.Accepts (indexWord aps w) ↔ ¬ Models φ w)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R)
    (h : redirectWith o R An C = some (D, n)) :
    (∀ w : Word, D.Accepts (indexWord aps w) ↔ Models φ w) ∧ Good o D := by
  unfold redirectWith at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hwf, hn⟩, hsb⟩, hd⟩ := hc
    have cw := wfb_spec C hwf
    cases hi : inclRamseyN R C Redirect.maxLetters Redirect.maxArcs with
    | none => rw [hi] at h; cases h
    | some m =>
        rw [hi] at h
        have hincl := inclRamseyN_sound R C _ _ m hi
        have hlang : ∀ w : Word, C.Accepts (indexWord aps w) ↔ Models φ w := by
          intro w
          constructor
          · intro hCw
            apply Classical.byContradiction
            intro hnm
            exact disjoint_sound C An hd _ hCw ((hAn w).mpr hnm)
          · intro hm
            exact hincl _ ((hR w).mpr hm)
        simp only at h
        split at h
        · rename_i D' hD'
          obtain ⟨l, wf, n1, sb⟩ := reduce_spec _ C D' cw hD'
          have hlang' : ∀ w : Word, D'.Accepts (indexWord aps w) ↔ Models φ w :=
            fun w => (l _).trans (hlang w)
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have hsbD : o.stateBased = true → D'.stateBased = true :=
              fun hs => sb.trans (hsb.trans (gR.sb hs))
            have hbD : o.buchi = true → D'.numSets = 1 :=
              fun hb => n1 (hn.trans (gR.buchi hb))
            by_cases hco : o.complete = true
            · obtain ⟨l2, wf2, c2, sb2, n2⟩ := complete_spec D' wf
              simp only [completeStage, hco, ite_true]
              exact ⟨fun w => (l2 _).trans (hlang' w), ⟨wf2, fun hs => sb2.trans (hsbD hs),
                fun hb => (n2 (by rw [hbD hb]; omega)).trans (hbD hb), fun _ => c2⟩⟩
            · simp only [completeStage, hco, Bool.false_eq_true, ite_false]
              exact ⟨hlang', ⟨wf, hsbD, hbD, fun hc => absurd hc hco⟩⟩
          · cases h
        · cases h
  · cases h

theorem redirectSinks_spec (o : Options) (aps : List String) (φ : LTL) (R An : GAut)
    (hAn : ∀ w : Word, An.Accepts (indexWord aps w) ↔ ¬ Models φ w)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R) :
    ∀ qs, (∀ w : Word, (redirectSinks o R An qs).Accepts (indexWord aps w) ↔ Models φ w) ∧
      Good o (redirectSinks o R An qs)
  | [] => ⟨hR, gR⟩
  | q :: qs => by
      have ih := redirectSinks_spec o aps φ R An hAn hR gR qs
      have hw : ∀ C D n, redirectWith o R An C = some (D, n) →
          (∀ w : Word, D.Accepts (indexWord aps w) ↔ Models φ w) ∧ Good o D :=
        fun C D n h => redirectWith_spec o aps φ R An C D n hAn hR gR h
      unfold redirectSinks
      dsimp only
      split
      · split
        · rename_i hD
          split at hD
          · cases hD
          · exact hw _ _ _ hD
        · split
          · rename_i hD
            exact hw _ _ _ hD
          · exact ih
      · exact ih

/-- The redirection stage keeps the language on the words of `aps` and the
options. -/
theorem redirectOpt_spec (o : Options) (aps : List String) (φ : LTL)
    (An : Option GAut) (R : GAut)
    (hAn : ∀ B, An = some B → ∀ w : Word, B.Accepts (indexWord aps w) ↔ ¬ Models φ w)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R) :
    (∀ w : Word, (redirectOpt o An R).Accepts (indexWord aps w) ↔ Models φ w) ∧
      Good o (redirectOpt o An R) := by
  cases An with
  | none => exact ⟨hR, gR⟩
  | some B =>
      simp only [redirectOpt, redirectStage]
      split
      · exact redirectSinks_spec o aps φ R B (hAn B rfl) hR gR _
      · exact ⟨hR, gR⟩

/-- `withGF`, stated on the words of `aps`: the `G F` automaton accepts
the models of `ψ`, which are those of `φ` there. -/
theorem withGF_index (o : Options) (ψ : Nnf) (aps : List String) (φ : LTL) (A A' : GAut)
    (hψ : ∀ w : Word, Nnf.Sat (indexWord aps w) 0 ψ ↔ Models φ w)
    (hl : ∀ w : Word, A.Accepts (indexWord aps w) ↔ Models φ w) (gA : Good o A)
    (h : withGF o ψ A = .ok A') :
    (∀ w : Word, A'.Accepts (indexWord aps w) ↔ Models φ w) ∧ Good o A' := by
  unfold withGF at h
  obtain ⟨r, hr, h⟩ := except_bind_ok h
  split at h
  · rename_i _ B
    obtain ⟨C, hC, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨sB, sbB⟩ := gfCand_spec _ ψ B hr
    have fC := finish_spec o B C _ sB sbB hC
    rcases fewerStates_cases A C with he | he <;> rw [he]
    · exact ⟨hl, gA⟩
    · exact ⟨fun w => (fC.1.lang _).trans (hψ w), final_good o C _ fC⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨hl, gA⟩

/-- The redirection stage, when enabled, keeps the language on the words
of `aps` and the options. -/
theorem redirectIf_spec (t : Tuning) (o : Options) (aps : List String) (φ : LTL)
    (An : Option GAut) (R : GAut)
    (hAn : ∀ B, An = some B → ∀ w : Word, B.Accepts (indexWord aps w) ↔ ¬ Models φ w)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R) :
    (∀ w : Word, (redirectIf t o An R).Accepts (indexWord aps w) ↔ Models φ w) ∧
      Good o (redirectIf t o An R) := by
  unfold redirectIf
  split
  · exact redirectOpt_spec o aps φ An R hAn hR gR
  · exact ⟨hR, gR⟩

/-- `keepDet` returns one of its arguments. -/
theorem keepDet_cases (o : Options) (R R' : GAut) : keepDet o R R' = R ∨ keepDet o R R' = R' := by
  unfold keepDet
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A stage guarded by `keepDet` keeps the language and the options. -/
theorem keepDet_spec (o : Options) (aps : List String) (φ : LTL) (R R' : GAut)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R)
    (hR' : ∀ w : Word, R'.Accepts (indexWord aps w) ↔ Models φ w) (gR' : Good o R') :
    (∀ w : Word, (keepDet o R R').Accepts (indexWord aps w) ↔ Models φ w) ∧
      Good o (keepDet o R R') := by
  rcases keepDet_cases o R R' with h | h <;> rw [h]
  · exact ⟨hR, gR⟩
  · exact ⟨hR', gR'⟩

/-- The deterministic stage keeps the language on the words of `aps` and
the options: either it returns `R`, or a candidate that was validated
against the automata of `φ` and of `¬φ`, completed when requested. -/
theorem detStage_spec (o : Options) (aps : List String) (φ : LTL) (A1 : GAut) (n : Nat)
    (bs : List GAut) (An0 : Option GAut) (R : GAut)
    (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps)
    (hAn0 : ∀ B, An0 = some B → ∀ w : Word, B.Accepts (indexWord aps w) ↔ ¬ Models φ w)
    (hA1 : ∀ w : Word, A1.Accepts (indexWord aps w) ↔ Models φ w)
    (hR : ∀ w : Word, R.Accepts (indexWord aps w) ↔ Models φ w) (gR : Good o R) :
    (∀ w : Word, (detStage o aps φ A1 n bs An0 R).Accepts (indexWord aps w) ↔ Models φ w) ∧
      Good o (detStage o aps φ A1 n bs An0 R) := by
  unfold detStage
  split
  · exact ⟨hR, gR⟩
  · split
    · exact ⟨hR, gR⟩
    · rename_i An hAn
      have sAn : ∀ w : Word, An.Accepts (indexWord aps w) ↔ ¬ Models φ w := by
        cases An0 with
        | some B =>
            simp only [detNeg, Option.some.injEq] at hAn
            subst hAn; exact hAn0 _ rfl
        | none => exact negFor_spec aps φ n true An hocc hAn
      split
      · rename_i C hC
        have hv : Det.valid o.buchi o.stateBased A1 An (detReduce o A1 An C) = true := by
          have h0 := Det.best_valid _ _ A1 An _ C hC
          unfold detReduce
          split
          · split
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              exact hc.2
            · exact h0
          · exact h0
        generalize detReduce o A1 An C = C at hv ⊢
        obtain ⟨cw, cb, cs, cin, cdis⟩ := Det.valid_sound _ _ A1 An C hv
        have hlang : ∀ w : Word, C.Accepts (indexWord aps w) ↔ Models φ w := by
          intro w
          constructor
          · intro hC
            apply Classical.byContradiction
            intro hn
            exact cdis _ hC ((sAn w).mpr hn)
          · intro hm
            exact cin _ ((hA1 w).mpr hm)
        by_cases hc : o.complete = true
        · obtain ⟨l, wf, c, sb, nn⟩ := complete_spec C cw
          simp only [completeStage, hc, ite_true]
          exact ⟨fun w => (l _).trans (hlang w), ⟨wf, fun h => sb.trans (cs h),
            fun h => (nn (by rw [cb h]; omega)).trans (cb h), fun _ => c⟩⟩
        · simp only [completeStage, hc, Bool.false_eq_true, ite_false]
          exact ⟨hlang, ⟨cw, cs, cb, fun h => absurd h hc⟩⟩
      · exact ⟨hR, gR⟩

/-- The explicit automaton of `tgbaAps` accepts the models of the
translated formula, on the words of propositions `aps` that contain those
of the formula, and meets the options. -/
theorem tgbaAps_spec (aps : List String) (t : Tuning) (o : Options) (φ : LTL) (G : GAut)
    (hocc : ∀ p, LTL.Occurs p (o.input φ) → p ∈ aps)
    (h : tgbaAps aps t o φ = .ok G) :
    (∀ w : Word, G.Accepts (indexWord aps w) ↔ Models (o.input φ) w) ∧ Good o G := by
  unfold tgbaAps at h
  simp only at h
  generalize hφ' : o.input φ = φ' at h hocc ⊢
  generalize hψ : xpush (simplify (xpush (toNnf aps true φ'))) = ψ at h
  have hψs : ∀ w : Word, Nnf.Sat (indexWord aps w) 0 ψ ↔ Models φ' w := by
    intro w
    rw [← hψ, front_lang aps φ' true hocc w]
    simp [polSat, Models]
  obtain ⟨⟨A1, n⟩, h1, h⟩ := except_bind_ok h
  obtain ⟨s1, sb1⟩ := front_spec o ψ A1 n h1
  have hlang1 : ∀ w : Word, A1.Accepts (indexWord aps w) ↔ Models φ' w :=
    fun w => (s1.lang _).trans (hψs w)
  have hneg : ∀ go B, negFor aps φ' n go = some B →
      ∀ w : Word, B.Accepts (indexWord aps w) ↔ ¬ Models φ' w :=
    fun go B hB => negFor_spec aps φ' n go B hocc hB
  generalize hAn0 : negFor aps φ' n _ = An0 at h
  -- merging before the Büchi and state-based stages
  obtain ⟨lm, gm, sbm⟩ := greedyOpt_spec {} aps φ' An0 A1
    (fun B hB => hneg _ B (hAn0.trans hB)) hlang1
    ⟨s1.wf, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  generalize greedyOpt {} An0 A1 = A1m at lm gm sbm h
  obtain ⟨A3, h3, h⟩ := except_bind_ok h
  have f3 := finish_spec o A1m A3 _ ⟨fun _ => Iff.rfl, gm.wf⟩ (sbm.trans sb1) h3
  obtain ⟨R, hR, h⟩ := except_bind_ok h
  obtain ⟨lR, gR⟩ := withGF_index o ψ aps φ' A3 R hψs
    (fun w => (f3.1.lang _).trans (lm w)) (final_good o A3 _ f3) hR
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨l0, g0⟩ := wdbaStage_spec o aps φ' A1 n _ R hocc hlang1 lR gR
  generalize wdbaStage o aps φ' A1 n _ R = G0 at l0 g0 ⊢
  have hAn1 : ∀ (c : Bool) B, (if c then negFor aps φ' n true else An0) = some B →
      ∀ w : Word, B.Accepts (indexWord aps w) ↔ ¬ Models φ' w := by
    intro c B hB
    cases c with
    | false => exact hneg _ _ (hAn0.trans hB)
    | true => exact hneg _ _ hB
  obtain ⟨l1, g1, -⟩ := greedyOpt_spec o aps φ' _ G0 (hAn1 _) l0 g0
  obtain ⟨l1, g1⟩ := keepDet_spec o aps φ' G0 _ l0 g0 l1 g1
  generalize keepDet o G0 (greedyOpt o _ G0) = G1 at l1 g1 ⊢
  obtain ⟨l2, g2⟩ := redirectIf_spec t o aps φ' _ G1 (hAn1 _) l1 g1
  obtain ⟨l2, g2⟩ := keepDet_spec o aps φ' G1 _ l1 g1 l2 g2
  generalize keepDet o G1 (redirectIf t o _ G1) = G2 at l2 g2 ⊢
  obtain ⟨l, g⟩ := detStage_spec o aps φ' A1 n _ _ G2 hocc (hAn1 _) hlang1 l2 g2
  generalize detStage o aps φ' A1 n _ _ G2 = G at l g ⊢
  exact ⟨l, g⟩

/-- The same over the propositions of the formula. -/
theorem tgbaWith_spec (t : Tuning) (o : Options) (φ : LTL) (G : GAut)
    (h : tgbaWith t o φ = .ok G) :
    (∀ w : Word, G.Accepts (indexWord (collectAps [] (o.input φ)) w) ↔ Models (o.input φ) w) ∧
      Good o G :=
  tgbaAps_spec _ t o φ G (fun p hp => collectAps_complete [] _ p hp) h

/-! ## Generic acceptance (`-G`) -/

theorem partOpts_input (o : Options) (c : Bool) (φ : LTL) : (partOpts o c).input φ = φ := by
  simp [partOpts, Options.input]

theorem EAut.Ok.weaken {E : EAut} {sb : Bool} (h : E.Ok true sb) (c : Bool) : E.Ok c sb :=
  ⟨h.wf, h.sets, fun _ => h.complete rfl, h.sb⟩

theorem isDetB_det (A : GAut) (h : isDetB A = true) : Wdba.isDet A = true := by
  unfold isDetB at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- What the `-G` stage proves of each automaton it builds for a formula
`φ` over the propositions `aps`. -/
def GenOk (aps : List String) (o : Options) (c : Bool) (φ : LTL) (E : EAut) : Prop :=
  (∀ w : Word, E.Accepts (indexWord aps w) ↔ Models φ w) ∧ E.Ok c o.stateBased

theorem wholeAut_spec (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL)
    (E : EAut) (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (h : wholeAut aps t o c φ = .ok E) :
    GenOk aps o c φ E := by
  unfold wholeAut at h
  obtain ⟨G, hG, h⟩ := except_bind_ok h
  obtain ⟨lG, gG⟩ := tgbaAps_spec aps t (partOpts o c) φ G (by rw [partOpts_input]; exact hocc) hG
  rw [partOpts_input] at lG
  have okG : GenOk aps o c φ ⟨G, .genBuchi G.numSets⟩ :=
    ⟨fun w => (EAut.accepts_genBuchi G _).trans (lG w),
      ⟨gG.wf, fun i hi => AccCond.sets_genBuchi _ i hi, gG.complete, gG.sb⟩⟩
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact okG
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact okG
    · split at h
      · rename_i D hD
        obtain ⟨lD, gD⟩ := tgbaAps_spec aps t (partOpts o true) (.not φ) D
          (by rw [partOpts_input]; exact hocc) hD
        rw [partOpts_input] at lD
        have hcD : D.Complete := gD.complete rfl
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          refine ⟨fun w => ?_, ⟨gD.wf, fun i hi => AccCond.sets_genCoBuchi _ i hi,
            fun _ => hcD, gD.sb⟩⟩
          rw [dual_accepts D gD.wf hcD hc.2, lD]
          exact Classical.not_not
        · exact okG
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h; exact okG

theorem leafAut_spec (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL)
    (E : EAut) (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (h : leafAut aps t o c φ = .ok E) :
    GenOk aps o c φ E := by
  unfold leafAut at h
  split at h
  · exact wholeAut_spec aps t o c φ E hocc h
  · cases h

theorem notCand_spec (aps : List String) (o : Options) (c : Bool) (a : LTL) (A E : EAut)
    (hA : GenOk aps o true a A) (h : notCand A = some E) : GenOk aps o c (.not a) E := by
  unfold notCand at h
  split at h
  · rename_i hd
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨fun w => ?_, ⟨hA.2.wf, fun i hi => by rw [AccCond.sets_neg] at hi; exact hA.2.sets i hi,
      fun _ => hA.2.complete rfl, hA.2.sb⟩⟩
    rw [neg_accepts A hA.2.wf (hA.2.complete rfl) (isDetB_det _ hd), hA.1]
    rfl
  · cases h

theorem prodCand_spec (aps : List String) (o : Options) (op : Generic.Op) (c : Bool) (a b φ : LTL)
    (A B E : EAut)
    (hφ : ∀ w, Models φ w ↔ op.Eval (Models a w) (Models b w))
    (hA : GenOk aps o ((Generic.needs op).1 || c) a A)
    (hB : GenOk aps o ((Generic.needs op).1 || c) b B)
    (h : prodCand op c A B = some E) : GenOk aps o c φ E := by
  unfold prodCand at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    obtain ⟨⟨hda, hdb⟩, -⟩ := hc
    split at h
    · rename_i P hP
      split at h
      · rename_i hcomp
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨wfP, nP, sbP, -⟩ := Generic.product_spec A.aut B.aut _ P hA.2.wf hB.2.wf hP
        -- the requirements of `product_lang`
        have okA : A.Ok true false ∨ (op = .and ∧ A.aut.WF) := by
          cases op
          · exact Or.inr ⟨rfl, hA.2.wf⟩
          all_goals exact Or.inl ⟨hA.2.wf, hA.2.sets, fun _ => hA.2.complete rfl, fun h => by cases h⟩
        have okB : B.Ok true false ∨ (op = .and ∧ B.aut.WF) := by
          cases op
          · exact Or.inr ⟨rfl, hB.2.wf⟩
          all_goals exact Or.inl ⟨hB.2.wf, hB.2.sets, fun _ => hB.2.complete rfl, fun h => by cases h⟩
        have da : (Generic.needs op).2.1 = true → Wdba.isDet A.aut = true := fun h1 => by
          rcases hda with h2 | h2
          · rw [h1] at h2; cases h2
          · exact isDetB_det _ h2
        have db : (Generic.needs op).2.2 = true → Wdba.isDet B.aut = true := fun h1 => by
          rcases hdb with h2 | h2
          · rw [h1] at h2; cases h2
          · exact isDetB_det _ h2
        refine ⟨fun w => ?_, ⟨wfP, fun i hi => ?_, fun hc => ?_, fun hs => ?_⟩⟩
        · rw [Generic.product_lang op A B P _ _ okA okB hA.2.sets da db hP, hA.1, hB.1, hφ]
        · show i < P.numSets
          rw [nP]
          rcases Generic.sets_combine op _ _ _ i hi with h | h
          · have := hA.2.sets i h; omega
          · obtain ⟨k, hk, rfl⟩ := AccCond.sets_shift _ _ i h
            have := hB.2.sets k hk; omega
        · rw [hc] at hcomp
          exact Generic.complete_of_check P (by simpa [isComplete] using hcomp)
        · rw [sbP]; exact hA.2.sb hs
      · cases h
    · cases h
  · cases h

/-- The meaning of the connectives of `binCand`. -/
theorem models_and (a b : LTL) (w : Word) :
    Models (.and a b) w ↔ Generic.Op.Eval .and (Models a w) (Models b w) := Iff.rfl

theorem models_or (a b : LTL) (w : Word) :
    Models (.or a b) w ↔ Generic.Op.Eval .or (Models a w) (Models b w) := Iff.rfl

theorem models_xor (a b : LTL) (w : Word) :
    Models (.xor a b) w ↔ Generic.Op.Eval .xor (Models a w) (Models b w) := by
  simp only [Models, Sat, Generic.Op.Eval]
  by_cases ha : Sat w 0 a <;> by_cases hb : Sat w 0 b <;> simp [ha, hb]

theorem models_equiv (a b : LTL) (w : Word) :
    Models (.equiv a b) w ↔ Generic.Op.Eval .equiv (Models a w) (Models b w) := by
  simp only [Models, Sat, Generic.Op.Eval]
  by_cases ha : Sat w 0 a <;> by_cases hb : Sat w 0 b <;> simp [ha, hb]

theorem models_implies (a b : LTL) (w : Word) :
    Models (.implies a b) w ↔ Generic.Op.Eval .implies (Models a w) (Models b w) := by
  simp only [Models, Sat, Generic.Op.Eval]
  by_cases ha : Sat w 0 a <;> by_cases hb : Sat w 0 b <;> simp [ha, hb]

theorem binCand_spec (aps : List String) (o : Options) (rec : Bool → LTL → Except String EAut)
    (hrec : ∀ c ψ E, (∀ p, LTL.Occurs p ψ → p ∈ aps) → rec c ψ = .ok E → GenOk aps o c ψ E)
    (op : Generic.Op) (c : Bool) (a b φ : LTL) (E : EAut)
    (hφ : ∀ w, Models φ w ↔ op.Eval (Models a w) (Models b w))
    (ha : ∀ p, LTL.Occurs p a → p ∈ aps) (hb : ∀ p, LTL.Occurs p b → p ∈ aps)
    (h : binCand rec op c a b = some E) : GenOk aps o c φ E := by
  unfold binCand at h
  simp only at h
  split at h
  · rename_i A hA
    split at h
    · cases h
    · split at h
      · rename_i B hB
        exact prodCand_spec aps o op c a b φ A B E hφ (hrec _ a A ha hA) (hrec _ b B hb hB) h
      · cases h
  · cases h

theorem pushNot_spec (a b : LTL) (h : pushNot a = some b) :
    (∀ w, Models b w ↔ Models (.not a) w) ∧ (∀ p, LTL.Occurs p b → LTL.Occurs p a) := by
  cases a with
  | not x =>
      simp only [pushNot, Option.some.injEq] at h; subst h
      exact ⟨fun w => Classical.not_not.symm, fun p hp => hp⟩
  | and x y =>
      simp only [pushNot, Option.some.injEq] at h; subst h
      refine ⟨fun w => ?_, fun p hp => hp⟩
      simp only [Models, Sat]
      by_cases hx : Sat w 0 x <;> by_cases hy : Sat w 0 y <;> simp [hx, hy]
  | or x y =>
      simp only [pushNot, Option.some.injEq] at h; subst h
      refine ⟨fun w => ?_, fun p hp => hp⟩
      simp only [Models, Sat]
      by_cases hx : Sat w 0 x <;> by_cases hy : Sat w 0 y <;> simp [hx, hy]
  | implies x y =>
      simp only [pushNot, Option.some.injEq] at h; subst h
      refine ⟨fun w => ?_, fun p hp => hp⟩
      simp only [Models, Sat]
      by_cases hx : Sat w 0 x <;> by_cases hy : Sat w 0 y <;> simp [hx, hy]
  | xor x y =>
      simp only [pushNot, Option.some.injEq] at h; subst h
      refine ⟨fun w => ?_, fun p hp => hp⟩
      simp only [Models, Sat]
      by_cases hx : Sat w 0 x <;> by_cases hy : Sat w 0 y <;> simp [hx, hy]
  | equiv x y =>
      simp only [pushNot, Option.some.injEq] at h; subst h
      exact ⟨fun w => Iff.rfl, fun p hp => hp⟩
  | _ => simp [pushNot] at h

theorem splitCand_spec (aps : List String) (o : Options) (rec : Bool → LTL → Except String EAut)
    (hrec : ∀ c ψ E, (∀ p, LTL.Occurs p ψ → p ∈ aps) → rec c ψ = .ok E → GenOk aps o c ψ E)
    (c : Bool) (φ : LTL) (E : EAut) (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps)
    (h : splitCand rec c φ = some E) : GenOk aps o c φ E := by
  cases φ with
  | not a =>
      simp only [splitCand] at h
      split at h
      · rename_i b hb
        cases hr : rec c b with
        | error _ => rw [hr] at h; cases h
        | ok B =>
          rw [hr] at h
          simp only [Except.toOption, Option.some.injEq] at h
          subst h
          obtain ⟨hl, hocc'⟩ := pushNot_spec a b hb
          obtain ⟨l, ok⟩ := hrec c b B (fun p hp => hocc p (hocc' p hp)) hr
          exact ⟨fun w => (l w).trans (hl w), ok⟩
      · split at h
        · rename_i A hA
          exact notCand_spec aps o c a A E (hrec true a A hocc hA) h
        · cases h
  | and a b =>
      exact binCand_spec aps o rec hrec .and c a b _ E (models_and a b)
        (fun p hp => hocc p (Or.inl hp)) (fun p hp => hocc p (Or.inr hp)) h
  | or a b =>
      exact binCand_spec aps o rec hrec .or c a b _ E (models_or a b)
        (fun p hp => hocc p (Or.inl hp)) (fun p hp => hocc p (Or.inr hp)) h
  | xor a b =>
      exact binCand_spec aps o rec hrec .xor c a b _ E (models_xor a b)
        (fun p hp => hocc p (Or.inl hp)) (fun p hp => hocc p (Or.inr hp)) h
  | equiv a b =>
      exact binCand_spec aps o rec hrec .equiv c a b _ E (models_equiv a b)
        (fun p hp => hocc p (Or.inl hp)) (fun p hp => hocc p (Or.inr hp)) h
  | implies a b =>
      exact binCand_spec aps o rec hrec .implies c a b _ E (models_implies a b)
        (fun p hp => hocc p (Or.inl hp)) (fun p hp => hocc p (Or.inr hp)) h
  | _ => simp [splitCand] at h

theorem betterE_cases (A B : EAut) : betterE A B = A ∨ betterE A B = B := by
  unfold betterE; split <;> simp

/-- Every automaton of the `-G` stage accepts the models of its formula
and meets the options. -/
theorem genAut_spec (aps : List String) (t : Tuning) (o : Options) :
    ∀ (fuel : Nat) (top c : Bool) (φ : LTL) (E : EAut), (∀ p, LTL.Occurs p φ → p ∈ aps) →
      genAut aps t o top fuel c φ = .ok E → GenOk aps o c φ E
  | 0, top, c, φ, E, hocc, h => by
      unfold genAut at h
      split at h
      · exact wholeAut_spec aps t o c φ E hocc h
      · exact leafAut_spec aps t o c φ E hocc h
  | fuel + 1, top, c, φ, E, hocc, h => by
      unfold genAut at h
      split at h
      · split at h
        · exact wholeAut_spec aps t o c φ E hocc h
        · exact leafAut_spec aps t o c φ E hocc h
      · split at h
        · rename_i P hP
          have okP := splitCand_spec aps o _ (fun c ψ E h1 h2 => genAut_spec aps t o fuel false c ψ E h1 h2)
            c φ P hocc hP
          split at h
          · cases h; exact okP
          · split at h
            · rename_i W hW
              cases h
              rcases betterE_cases W P with he | he <;> rw [he]
              · exact wholeAut_spec aps t o c φ W hocc hW
              · exact okP
            · cases h; exact okP
        · split at h
          · exact wholeAut_spec aps t o c φ E hocc h
          · cases h

/-! ## Parity acceptance (`-P`, `-p`) -/

theorem parityCand_spec (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL)
    (E : EAut) (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (h : parityCand aps t o c φ = .ok E) :
    GenOk aps o c φ E := by
  unfold parityCand at h
  obtain ⟨E0, h0, h⟩ := except_bind_ok h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact genAut_spec aps t o genDepth true c φ E0 hocc h0
  · exact wholeAut_spec aps t o c φ E hocc h

theorem dualCand_spec (aps : List String) (t : Tuning) (o : Options) (φ : LTL) (E : EAut)
    (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (h : dualCand aps t o φ = some E) :
    GenOk aps o true φ E := by
  unfold dualCand at h
  split at h
  · rename_i D hD
    split at h
    · rename_i hd
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨lD, gD⟩ := tgbaAps_spec aps t (partOpts o true) (.not φ) D
        (by rw [partOpts_input]; exact hocc) hD
      rw [partOpts_input] at lD
      have hcD : D.Complete := gD.complete rfl
      refine ⟨fun w => ?_, ⟨gD.wf, fun i hi => AccCond.sets_genCoBuchi _ i hi,
        fun _ => hcD, gD.sb⟩⟩
      rw [dual_accepts D gD.wf hcD (isDetB_det _ hd), lD]
      exact Classical.not_not
    · cases h
  · cases h

theorem smallestE_mem : ∀ (l : List EAut) (E : EAut), smallestE l = some E → E ∈ l
  | [], _, h => by simp [smallestE] at h
  | A :: l, E, h => by
      unfold smallestE at h
      split at h
      · rename_i F hF
        simp only [Option.some.injEq] at h
        split at h
        · subst h; exact List.mem_cons_of_mem _ (smallestE_mem l F hF)
        · subst h; exact List.mem_cons_self
      · simp only [Option.some.injEq] at h
        subst h; exact List.mem_cons_self

/-- What the parity stage proves of its automata: the language of `φ`,
well-formedness. -/
def ParOk (aps : List String) (φ : LTL) (E : EAut) : Prop :=
  (∀ w : Word, E.Accepts (indexWord aps w) ↔ Models φ w) ∧ E.aut.WF

theorem genOk_parOk {aps : List String} {o : Options} {c : Bool} {φ : LTL} {E : EAut}
    (h : GenOk aps o c φ E) : ParOk aps φ E := ⟨h.1, h.2.wf⟩

/-- The proved determinization needs no validation (`PSafra.determinize_spec`). -/
theorem provedDet_spec (aps : List String) (t : Tuning) (o : Options) (φ : LTL) (P : EAut)
    (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (h : provedDet aps t o φ = .ok P) :
    ParOk aps φ P := by
  unfold provedDet at h
  have hin :
      ({ partOpts o false with buchi := true, stateBased := false } : Options).input φ = φ := by
    simp [partOpts, Options.input]
  obtain ⟨B, hB, h⟩ := except_bind_ok h
  obtain ⟨lB, gB⟩ := tgbaAps_spec aps t _ φ B (by rw [hin]; exact hocc) hB
  rw [hin] at lB
  obtain ⟨P0, hP0, h⟩ := except_bind_ok h
  obtain ⟨lP, wP, -, sP, -, -⟩ :=
    PSafra.determinize_spec B (by rw [gB.buchi rfl]; exact Nat.le_refl _) (provedDetLimit B) P0 hP0
  have ok0 : ParOk aps φ P0 := ⟨fun w => (lP _).trans (lB w), wP⟩
  split at h
  · obtain ⟨S, hS, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨lS, wS, -, -⟩ := PSafra.toStateBased_eAut P0 wP sP stateLimit S hS
    exact ⟨fun w => (lS _).trans (ok0.1 w), wS⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ok0

theorem detParity_spec (aps : List String) (t : Tuning) (o : Options) (fb : Bool) (φ : LTL)
    (P : EAut) (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (h : detParity aps t o fb φ = .ok P) :
    ParOk aps φ P := by
  unfold detParity at h
  simp only at h
  have hin : ∀ ψ : LTL, ({ partOpts o true with buchi := true, stateBased := false } : Options).input ψ = ψ := by
    intro ψ; simp [partOpts, Options.input]
  obtain ⟨B, hB, h⟩ := except_bind_ok h
  obtain ⟨Bn, hBn, h⟩ := except_bind_ok h
  obtain ⟨lB, -⟩ := tgbaAps_spec aps t _ φ B (by rw [hin]; exact hocc) hB
  obtain ⟨lBn, -⟩ := tgbaAps_spec aps t _ (.not φ) Bn (by rw [hin]; exact hocc) hBn
  rw [hin] at lB lBn
  split at h
  · rename_i P' hP'
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hv := (List.mem_filter.mp (smallestE_mem _ _ hP')).2
    obtain ⟨hwf, -, -, hl⟩ := Parity.valid_sound B Bn P' hv
    exact ⟨fun w => hl _ _ (lB w) (lBn w), hwf⟩
  · split at h
    · exact provedDet_spec aps t o φ P hocc h
    · split at h <;> cases h

theorem parityDet_spec (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL)
    (E E' : EAut) (split : Bool) (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (ok0 : ParOk aps φ E)
    (h : parityDet aps t o c φ E split = .ok E') : ParOk aps φ E' := by
  unfold parityDet at h
  obtain ⟨W, hW, h⟩ := except_bind_ok h
  have okW : ParOk aps φ W := by
    unfold wholeIf at hW
    split at hW
    · exact genOk_parOk (wholeAut_spec aps t o c φ W hocc hW)
    · simp only [Except.ok.injEq] at hW
      subst hW; exact ok0
  simp only at h
  split at h
  · rename_i C hC
    have okC : ParOk aps φ C := by
      have hm := (List.mem_filter.mp (smallestE_mem _ _ hC)).1
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      · exact ok0
      · exact okW
      · cases hd : dualCand aps t o φ with
        | none => rw [hd] at hm; cases hm
        | some D =>
            rw [hd] at hm
            simp only [Option.toList_some, List.mem_singleton] at hm
            subst hm
            exact genOk_parOk (dualCand_spec aps t o φ _ hocc hd)
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact okC
    · split at h
      · rename_i D hD
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        split
        · exact detParity_spec aps t o false φ D hocc hD
        · exact okC
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h; exact okC
  · exact detParity_spec aps t o true φ E' hocc h

theorem parityAut_spec (aps : List String) (t : Tuning) (o : Options) (c : Bool) (φ : LTL)
    (E : EAut) (hocc : ∀ p, LTL.Occurs p φ → p ∈ aps) (h : parityAut aps t o c φ = .ok E) :
    ParOk aps φ E := by
  have drop : ∀ F, ParOk aps φ F → ParOk aps φ (Parity.dropAll F) := by
    intro F hF
    obtain ⟨wf, -, l⟩ := Parity.dropAll_keeps F hF.2
    exact ⟨fun w => (l _).trans (hF.1 w), wf⟩
  unfold parityAut at h
  obtain ⟨E0, h0, h⟩ := except_bind_ok h
  have ok0 := genOk_parOk (parityCand_spec aps t o c φ E0 hocc h0)
  simp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; exact drop _ ok0
  · obtain ⟨D, hD, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact drop _ (parityDet_spec aps t o c φ E0 D _ hocc ok0 hD)

/-- The automaton of `-P`, `-p` fulfils the contract. -/
theorem parityWith_correct (t : Tuning) (o : Options) (φ : LTL) (A : Aut)
    (hp : o.parityOut = true) (h : parityWith t o φ = .ok A) : Fulfils o φ A := by
  have hpo := hp
  unfold Options.parityOut at hpo
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpo
  obtain ⟨⟨⟨hpar, hb⟩, hg⟩, hmo⟩ := hpo
  unfold parityWith at h
  simp only at h
  obtain ⟨E0, h0, h⟩ := except_bind_ok h
  have ok0 := parityAut_spec _ t o o.complete (o.input φ) E0
    (fun p hp => collectAps_complete [] _ p hp) h0
  generalize hE : Parity.toKind o.parityMax o.parityOdd
    (if o.colored then Parity.colorize E0 else E0) = E at h
  have hk : Parity.Keeps E0 E := by
    rw [← hE]
    refine Parity.Keeps.trans ?_ (Parity.toKind_keeps _ _ _)
    split
    · exact Parity.colorize_keeps _
    · exact Parity.Keeps.refl _
  obtain ⟨-, -, lE⟩ := hk ok0.2
  split at h
  · rename_i hc
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold parityShapeOk at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨hkind, hwfb⟩, hcomp⟩, hsb⟩, hcol⟩, hdet⟩ := hc
    have hwf := wfb_spec _ hwfb
    obtain ⟨⟨mx, od⟩, -, hkd⟩ := List.any_eq_true.mp hkind
    simp only [Bool.and_eq_true, beq_iff_eq] at hkd
    obtain ⟨⟨hm, ho⟩, hacc⟩ := hkd
    refine ⟨eAut_hoa_wf _ E hwf (fun i hi => by rw [hacc] at hi; exact AccCond.sets_parity _ _ _ i hi),
      fun _ w => ?_, fun hb' => ?_, fun hs => ?_, fun hc' => ?_, fun hg' => ?_, fun _ => ?_,
      fun _ hc' => ?_, fun _ hd' => ?_, fun hm' => ?_⟩
    · unfold eToAut; rw [eAut_hoa_accepts, lE, ok0.1]
    · rw [hb] at hb'; cases hb'
    · rcases hsb with h1 | h1
      · rw [hs] at h1; cases h1
      · exact h1
    · rcases hcomp with h1 | h1
      · rw [hc'] at h1; cases h1
      · exact eAut_hoa_complete _ E (Generic.complete_of_check _ (by simpa [isComplete] using h1))
    · rcases hg' with ⟨_, h1⟩ | h1
      · rw [hp] at h1; cases h1
      · rw [hb] at h1; cases h1
    · refine ⟨mx, od, ?_, ?_, hacc⟩
      · cases hw : o.parityMax with
        | none => exact Or.inl rfl
        | some b => rw [hw] at hm; simp at hm; exact Or.inr (by rw [hm])
      · cases hw : o.parityOdd with
        | none => exact Or.inl rfl
        | some b => rw [hw] at ho; simp at ho; exact Or.inr (by rw [ho])
    · rcases hcol with h1 | h1
      · rw [hc'] at h1; cases h1
      · exact Aut.coloredB_spec _ h1
    · rcases hdet with h1 | h1
      · rw [hd'] at h1; cases h1
      · exact Aut.isDetB_spec _ h1
    · rw [hmo] at hm'; cases hm'
  · cases h
/-! ## Monitors (`-M`) -/

theorem monOpts_input (o : Options) (φ : LTL) : (monOpts o).input φ = o.input φ := rfl

/-- The monitor before completion accepts the safety closure of the
models of the formula, on the words of propositions `aps`. -/
theorem monitorG_spec (aps : List String) (t : Tuning) (o : Options) (φ : LTL) (R : GAut)
    (hocc : ∀ p, LTL.Occurs p (o.input φ) → p ∈ aps) (h : monitorG aps t o φ = .ok R) :
    (∀ w : Word, R.Accepts (indexWord aps w) ↔ SafetyClosure (Models (o.input φ)) w) ∧
      R.WF ∧ R.numSets = 0 ∧ R.stateBased = true := by
  unfold monitorG at h
  obtain ⟨G, hG, h⟩ := except_bind_ok h
  obtain ⟨lG, gG⟩ := tgbaAps_spec aps t (monOpts o) φ G (by rw [monOpts_input]; exact hocc) hG
  rw [monOpts_input] at lG
  obtain ⟨M, hM, h⟩ := except_bind_ok h
  obtain ⟨lM, wM, nM, sM⟩ := Monitor.monitorOf_spec aps G M gG.wf stateLimit hM
  obtain ⟨R1, hR1, h⟩ := except_bind_ok h
  obtain ⟨l1, w1, -, s1⟩ := reduce_spec false M R1 wM hR1
  dsimp only at h
  -- the monitor before the deterministic stage, as a word-level statement
  have hok : ∀ B : GAut, (∀ w, B.Accepts w ↔ M.Accepts w) → B.WF → B.numSets = 0 →
      B.stateBased = true →
      (∀ w : Word, B.Accepts (indexWord aps w) ↔ SafetyClosure (Models (o.input φ)) w) ∧
        B.WF ∧ B.numSets = 0 ∧ B.stateBased = true := by
    intro B lB wB nB sB
    refine ⟨fun w => ?_, wB, nB, sB⟩
    rw [lB, lM]
    unfold SafetyClosure
    simp only [lG]
  have h2 : ∀ w, (if R1.numSets = 0 then R1 else M).Accepts w ↔ M.Accepts w := by
    intro w; split
    · exact l1 w
    · exact Iff.rfl
  have w2 : (if R1.numSets = 0 then R1 else M).WF := by split; exact w1; exact wM
  have n2 : (if R1.numSets = 0 then R1 else M).numSets = 0 := by split; assumption; exact nM
  have s2 : (if R1.numSets = 0 then R1 else M).stateBased = true := by
    split; exact s1.trans sM; exact sM
  generalize (if R1.numSets = 0 then R1 else M) = R2 at h h2 w2 n2 s2
  split at h
  · obtain ⟨l, w, n, sb⟩ := Monitor.detMonitor_spec R2 stateLimit R n2 h
    exact hok R (fun x => (l x).trans (h2 x)) w n sb
  · split at h
    · rename_i D hD
      obtain ⟨l, w, n, sb⟩ := Monitor.detMonitor_spec R2 _ D n2 hD
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      split
      · exact hok D (fun x => (l x).trans (h2 x)) w n sb
      · exact hok R2 h2 w2 n2 s2
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact hok _ h2 w2 n2 s2

/-- Every monitor that `monitorWith` returns fulfils the contract. -/
theorem monitorWith_correct (t : Tuning) (o : Options) (φ : LTL) (A : Aut) (hm : o.monitor = true)
    (h : monitorWith t o φ = .ok A) : Fulfils o φ A := by
  unfold monitorWith at h
  split at h
  · cases h
  · rename_i hbg
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hbg
    obtain ⟨R, hR, h⟩ := except_bind_ok h
    obtain ⟨l, wf, n, sb⟩ := monitorG_spec _ t o φ R (fun p hp => collectAps_complete [] _ p hp) hR
    dsimp only at h
    split at h
    · cases h
    · rename_i hdet
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hC : (∀ w, (completeStage o R).Accepts w ↔ R.Accepts w) ∧ (completeStage o R).WF ∧
          (o.complete = true → (completeStage o R).Complete) ∧
          (completeStage o R).stateBased = R.stateBased ∧
          (o.complete = false → completeStage o R = R) := by
        by_cases hc : o.complete = true
        · obtain ⟨cl, cw, cc, cs, -⟩ := complete_spec R wf
          have he : completeStage o R = complete R := by simp [completeStage, hc]
          rw [he]
          exact ⟨cl, cw, fun _ => cc, cs, fun h => by rw [hc] at h; cases h⟩
        · have he : completeStage o R = R := by simp [completeStage, hc]
          rw [he]
          exact ⟨fun _ => Iff.rfl, wf, fun h => absurd h hc, rfl, fun _ => rfl⟩
      obtain ⟨cl, cw, cc, cs, cid⟩ := hC
      unfold Fulfils
      have hpo : o.parityOut = false := by simp [Options.parityOut, hm]
      refine ⟨toAut_wf _ _ cw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hf; rw [hm] at hf; cases hf
      · intro hb; rw [hbg.1] at hb; cases hb
      · intro _; exact cs.trans sb
      · intro hc; exact toAut_complete _ _ (cc hc)
      · intro _; rfl
      · intro h'; rw [hpo] at h'; cases h'
      · intro h'; rw [hpo] at h'; cases h'
      · intro h'; rw [hpo] at h'; cases h'
      refine fun _ => ⟨fun w => ?_, fun hc => ?_, fun hd => ?_⟩
      · rw [toAut_accepts, cl, l]
      · have hc' : o.complete = false := by simpa using hc
        rw [cid hc']
        exact ⟨n, by simp [toAut, n, AccCond.genBuchi, AccCond.conj]⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at hdet
        exact Aut.isDetB_spec _ (hdet hd)

/-- The Spot contract holds for every result of `translateWith`, whatever
the tuning. -/
theorem translateWith_correct (t : Tuning) (o : Options) (φ : LTL) (A : Aut)
    (h : translateWith t o φ = .ok A) : Fulfils o φ A := by
  unfold translateWith at h
  split at h
  · rename_i hm
    exact monitorWith_correct t o φ A hm h
  rename_i hm
  have hm' : o.monitor = false := by simpa using hm
  have hmon : o.monitor = true → False := fun h' => by rw [hm'] at h'; cases h'
  split at h
  · rename_i hp
    exact parityWith_correct t o φ A hp h
  rename_i hnp
  have hnp' : o.parityOut = false := by simpa using hnp
  split at h
  · rename_i hgen
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgen
    unfold genericWith at h
    simp only at h
    obtain ⟨E, hE, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨l, ok⟩ := genAut_spec _ t o genDepth true o.complete (o.input φ) E
      (fun p hp => collectAps_complete [] _ p hp) hE
    refine ⟨eAut_hoa_wf _ E ok.wf ok.sets, fun _ w => ?_, fun hb => ?_, ok.sb,
      fun hc => eAut_hoa_complete _ E (ok.complete hc), fun hg => ?_, fun h' => ?_,
      fun h' => ?_, fun h' => ?_, fun h' => (hmon h').elim⟩
    · unfold eToAut; rw [eAut_hoa_accepts, l]
    · rw [hgen.2] at hb; cases hb
    · rw [hgen.1, hgen.2] at hg; simp at hg
    all_goals (rw [hnp'] at h'; cases h')
  · obtain ⟨G, hG, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨l, g⟩ := tgbaWith_spec t o φ G hG
    exact ⟨toAut_wf _ _ g.wf, fun _ w => by rw [toAut_accepts, l], g.buchi, g.sb,
      fun hc => toAut_complete _ _ (g.complete hc), fun _ => rfl,
      (fun h' => by rw [hnp'] at h'; cases h'), (fun h' => by rw [hnp'] at h'; cases h'),
      (fun h' => by rw [hnp'] at h'; cases h'), fun h' => (hmon h').elim⟩

/-- The Spot contract holds for every result of `translate`. -/
theorem translate_correct (o : Options) (φ : LTL) (A : Aut) (h : translate o φ = .ok A) :
    Fulfils o φ A :=
  translateWith_correct {} o φ A h

end Ltl2tgba
