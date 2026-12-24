/-
Module: Proofs — the determinization accepts only words of the Büchi automaton

`sound`: if the run of trees of `PSafra` on a word (`DRun`) eventually
emits no colour below `2b + 1` and emits `2b + 1` (brace `b` green)
infinitely often, the Büchi automaton has a run on the word with
infinitely many accepting edges.

The argument is Safra's: from some point on brace `b` stays, with the
same number (`step_keep`); after each green step every state in `b` ends
its path at `b`, and at the next green step every state in `b` is deeper
in `b`, so it was reached from a state in `b` at the previous green step
by a path with an accepting edge (`segment`).  König's lemma on these
levels (`levels_konig`) and the concatenation of the paths
(`buchi_of_levels`) give the run.
-/

import Ltl2tgba.Proof.PSafraBraces

namespace Ltl2tgba
namespace PSafra

/-! ## Paths of the Büchi automaton -/

/-- A path of `B` reading `w i, …, w (j - 1)` from `q` at position `i` to
`q'` at position `j`, with an accepting edge when `acc`. -/
def Frag (B : GAut) (w : IWord) (i j q q' : Nat) (acc : Bool) : Prop :=
  ∃ (qs : Nat → Nat) (es : Nat → IEdge), i ≤ j ∧ qs i = q ∧ qs j = q' ∧
    (∀ t, i ≤ t → t < j →
      es t ∈ B.out (qs t) ∧ (es t).dst = qs (t + 1) ∧ (es t).label.eval (w t) = true) ∧
    (acc = true → ∃ t, i ≤ t ∧ t < j ∧ Safra.accEdge B (qs t) (es t) = true)

theorem frag_refl (B : GAut) (w : IWord) (i q : Nat) : Frag B w i i q q false :=
  ⟨fun _ => q, fun _ => default, Nat.le_refl _, rfl, rfl, fun _ h1 h2 => by omega,
    fun h => by cases h⟩

theorem frag_step (B : GAut) (w : IWord) (i j q q' : Nat) (a : Bool) (h : Frag B w i j q q' a)
    (e : IEdge) (he : e ∈ B.out q') (hv : e.label.eval (w j) = true) :
    Frag B w i (j + 1) q e.dst (a || Safra.accEdge B q' e) := by
  obtain ⟨qs, es, hij, h0, h1, hs, ha⟩ := h
  refine ⟨fun t => if t ≤ j then qs t else e.dst, fun t => if t < j then es t else e,
    by omega, by simp [hij, h0], by simp [show ¬ j + 1 ≤ j by omega], fun t ht1 ht2 => ?_,
    fun hacc => ?_⟩
  · by_cases htj : t < j
    · obtain ⟨a1, a2, a3⟩ := hs t ht1 htj
      simp [htj, Nat.le_of_lt htj, show t + 1 ≤ j by omega, a1, a2, a3]
    · have : t = j := by omega
      subst this
      simp [h1, he, hv, show ¬ t + 1 ≤ t by omega]
  · by_cases hq : Safra.accEdge B q' e = true
    · exact ⟨j, hij, by omega, by simp [h1, hq]⟩
    · have ha' : a = true := by simp [hq] at hacc; exact hacc
      obtain ⟨t, ht1, ht2, ht3⟩ := ha ha'
      exact ⟨t, ht1, by omega, by simp [Nat.le_of_lt ht2, ht2, ht3]⟩

/-! ## König's lemma on levels -/

section Levels

variable (X : Nat → List Nat) (R : Nat → Nat → Nat → Prop)

/-- A chain of `m` related elements of the levels from `q` at level `k`. -/
def Chain : Nat → Nat → Nat → Prop
  | _, _, 0 => True
  | k, q, m + 1 => ∃ q', q' ∈ X (k + 1) ∧ R k q q' ∧ Chain (k + 1) q' m

theorem chain_mono : ∀ (m k q : Nat), Chain X R k q (m + 1) → Chain X R k q m
  | 0, _, _, _ => trivial
  | m + 1, k, _, ⟨q', hq', hr, hc⟩ => ⟨q', hq', hr, chain_mono m (k + 1) q' hc⟩

theorem chain_le (k q : Nat) : ∀ (m n : Nat), n ≤ m → Chain X R k q m → Chain X R k q n
  | m, n, hnm, h => by
      induction m with
      | zero => rw [Nat.le_zero.mp hnm]; exact h
      | succ m ih =>
          rcases Nat.lt_or_ge n (m + 1) with hl | hl
          · exact ih (by omega) (chain_mono X R m k q h)
          · rw [show n = m + 1 by omega]; exact h

theorem chain_back (hs : ∀ k q', q' ∈ X (k + 1) → ∃ q, q ∈ X k ∧ R k q q') :
    ∀ (m k q' : Nat), q' ∈ X (k + m) → ∃ q, q ∈ X k ∧ Chain X R k q m
  | 0, _, q', h => ⟨q', h, trivial⟩
  | m + 1, k, q', h => by
      obtain ⟨q1, hq1, hc⟩ := chain_back hs m (k + 1) q' (by rw [Nat.add_right_comm]; exact h)
      obtain ⟨q, hq, hr⟩ := hs k q1 hq1
      exact ⟨q, hq, q1, hq1, hr, hc⟩

/-- Finitely many elements that each fail at some length fail at a
common one. -/
theorem common_bound (P : Nat → Nat → Prop) (hP : ∀ q m n, n ≤ m → P q m → P q n) :
    ∀ l : List Nat, (∀ q, q ∈ l → ∃ m, ¬ P q m) → ∃ M, ∀ q, q ∈ l → ¬ P q M
  | [], _ => ⟨0, fun _ h => by simp at h⟩
  | y :: l, h => by
      obtain ⟨M, hM⟩ := common_bound P hP l (fun q hq => h q (List.mem_cons_of_mem _ hq))
      obtain ⟨my, hmy⟩ := h y List.mem_cons_self
      refine ⟨max M my, fun q hq hp => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hmy (hP _ _ _ (by omega) hp)
      · exact hM q hq (hP _ _ _ (by omega) hp)

/-- Chains of every length. -/
def ExtC (k q : Nat) : Prop := ∀ m, Chain X R k q m

theorem extC_step (k q : Nat) (h : ExtC X R k q) :
    ∃ q', q' ∈ X (k + 1) ∧ R k q q' ∧ ExtC X R (k + 1) q' := by
  classical
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨M, hM⟩ := common_bound (fun q' m => Chain X R (k + 1) q' m)
    (fun q' m n hnm hp => chain_le X R (k + 1) q' m n hnm hp)
    ((X (k + 1)).filter fun q' => decide (R k q q'))
    (fun q' hq' => by
      obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq'
      have hr : R k q q' := of_decide_eq_true hq2
      refine Classical.byContradiction fun hn => hc ⟨q', hq1, hr, fun m => ?_⟩
      exact Classical.byContradiction fun hm => hn ⟨m, hm⟩)
  obtain ⟨q', hq', hr, hch⟩ := h (M + 1)
  exact hM q' (List.mem_filter.mpr ⟨hq', decide_eq_true hr⟩) hch

private theorem dite_pos' {p : Prop} [Decidable p] {α : Sort _} {a : p → α} {b : ¬ p → α}
    (h : p) : (if h : p then a h else b h) = a h := by simp [h]

/-- König's lemma for levels: when every element of a level is related to
an element of the previous one and no level is empty, there is an
infinite chain. -/
theorem levels_konig (hs : ∀ k q', q' ∈ X (k + 1) → ∃ q, q ∈ X k ∧ R k q q')
    (hne : ∀ k, ∃ q, q ∈ X k) :
    ∃ c : Nat → Nat, (∀ k, c k ∈ X k) ∧ ∀ k, R k (c k) (c (k + 1)) := by
  classical
  have h0 : ∃ q, q ∈ X 0 ∧ ExtC X R 0 q := by
    refine Classical.byContradiction fun hc => ?_
    obtain ⟨M, hM⟩ := common_bound (fun q m => Chain X R 0 q m)
      (fun q m n hnm hp => chain_le X R 0 q m n hnm hp) (X 0)
      (fun q hq => Classical.byContradiction fun hn => hc ⟨q, hq, fun m =>
        Classical.byContradiction fun hm => hn ⟨m, hm⟩⟩)
    obtain ⟨q', hq'⟩ := hne M
    obtain ⟨q, hq, hch⟩ := chain_back X R hs M 0 q' (by simpa using hq')
    exact hM q hq hch
  let nxt : Nat → Nat → Nat := fun k q =>
    if h : ExtC X R k q then Classical.choose (extC_step X R k q h) else 0
  let c : Nat → Nat := fun n =>
    Nat.rec (motive := fun _ => Nat) (Classical.choose h0) (fun k q => nxt k q) n
  have hc : ∀ k, c k ∈ X k ∧ ExtC X R k (c k) := by
    intro k
    induction k with
    | zero => exact (Classical.choose_spec h0)
    | succ k ih =>
        show nxt k (c k) ∈ X (k + 1) ∧ ExtC X R (k + 1) (nxt k (c k))
        simp only [nxt, dite_pos' ih.2]
        have := Classical.choose_spec (extC_step X R k (c k) ih.2)
        exact ⟨this.1, this.2.2⟩
  refine ⟨c, fun k => (hc k).1, fun k => ?_⟩
  show R k (c k) (nxt k (c k))
  simp only [nxt, dite_pos' (hc k).2]
  exact (Classical.choose_spec (extC_step X R k (c k) (hc k).2)).2.1

end Levels

/-! ## Concatenating paths -/

/-- The segment of position `t`: none before `a 0`, else the `k` with
`a k ≤ t < a (k + 1)`. -/
def segOf (a : Nat → Nat) : Nat → Option Nat
  | 0 => if 0 < a 0 then none else some 0
  | t + 1 => match segOf a t with
    | none => if t + 1 < a 0 then none else some 0
    | some k => if t + 1 < a (k + 1) then some k else some (k + 1)

theorem mono_of_succ (a : Nat → Nat) (ha : ∀ k, a k < a (k + 1)) :
    ∀ k k', k < k' → a k < a k'
  | k, k', h => by
      induction k' with
      | zero => omega
      | succ k' ih =>
          rcases Nat.lt_or_ge k k' with hl | hl
          · have := ih hl; have := ha k'; omega
          · rw [show k = k' by omega]; exact ha k'

theorem mono_le (a : Nat → Nat) (ha : ∀ k, a k < a (k + 1)) (k k' : Nat) (h : k ≤ k') :
    a k ≤ a k' := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · rw [h]; exact Nat.le_refl _
  · exact Nat.le_of_lt (mono_of_succ a ha k k' h)

theorem segOf_spec (a : Nat → Nat) (ha : ∀ k, a k < a (k + 1)) :
    ∀ t, (segOf a t = none ↔ t < a 0) ∧ ∀ k, segOf a t = some k → a k ≤ t ∧ t < a (k + 1)
  | 0 => by
      by_cases h : 0 < a 0
      · have e : segOf a 0 = none := by simp [segOf, h]
        rw [e]; exact ⟨⟨fun _ => h, fun _ => rfl⟩, fun k hk => by cases hk⟩
      · have e : segOf a 0 = some 0 := by simp [segOf, h]
        rw [e]
        refine ⟨⟨fun h' => (by cases h'), fun h' => absurd h' h⟩, fun k hk => ?_⟩
        cases hk; have := ha 0; omega
  | t + 1 => by
      have ih := segOf_spec a ha t
      cases hs : segOf a t with
      | none =>
          by_cases h : t + 1 < a 0
          · have e : segOf a (t + 1) = none := by simp [segOf, hs, h]
            rw [e]; exact ⟨⟨fun _ => h, fun _ => rfl⟩, fun k hk => by cases hk⟩
          · have e : segOf a (t + 1) = some 0 := by simp [segOf, hs, h]
            rw [e]
            refine ⟨⟨fun h' => (by cases h'), fun h' => absurd h' h⟩, fun k hk => ?_⟩
            cases hk; have := ha 0; have := ih.1.mp hs; omega
      | some k =>
          obtain ⟨h1, h2⟩ := ih.2 k hs
          have h0k := mono_le a ha 0 k (Nat.zero_le _)
          by_cases h : t + 1 < a (k + 1)
          · have e : segOf a (t + 1) = some k := by simp [segOf, hs, h]
            rw [e]
            refine ⟨⟨fun h' => (by cases h'), fun h' => (by omega)⟩, fun k' hk => ?_⟩
            cases hk; omega
          · have e : segOf a (t + 1) = some (k + 1) := by simp [segOf, hs, h]
            rw [e]
            refine ⟨⟨fun h' => (by cases h'), fun h' => (by omega)⟩, fun k' hk => ?_⟩
            cases hk; have := ha (k + 1); omega

theorem segOf_of (a : Nat → Nat) (ha : ∀ k, a k < a (k + 1)) (t k : Nat) (h1 : a k ≤ t)
    (h2 : t < a (k + 1)) : segOf a t = some k := by
  have hs := segOf_spec a ha t
  cases h : segOf a t with
  | none =>
      have := hs.1.mp h
      have := mono_le a ha 0 k (Nat.zero_le _)
      omega
  | some k' =>
      obtain ⟨g1, g2⟩ := hs.2 k' h
      rcases Nat.lt_trichotomy k k' with hl | hl | hl
      · have := mono_le a ha (k + 1) k' hl; omega
      · rw [hl]
      · have := mono_le a ha (k' + 1) k hl; omega

theorem le_self_of_mono (a : Nat → Nat) (ha : ∀ k, a k < a (k + 1)) : ∀ k, k ≤ a k
  | 0 => Nat.zero_le _
  | k + 1 => by have := le_self_of_mono a ha k; have := ha k; omega

/-- König's lemma and concatenation: levels `X k` of states at positions
`a k`, each state of a level reached from one of the previous level by a
path with an accepting edge, the first reached from the start, give a run
with infinitely many accepting edges. -/
theorem buchi_of_levels (B : GAut) (w : IWord) (a : Nat → Nat) (X : Nat → List Nat)
    (h0 : ∀ q, q ∈ X 0 → ∃ x, Frag B w 0 (a 0) B.start q x)
    (hs : ∀ k q', q' ∈ X (k + 1) → ∃ q, q ∈ X k ∧ Frag B w (a k) (a (k + 1)) q q' true)
    (hne : ∀ k, ∃ q, q ∈ X k) :
    ∃ qs es, B.IsRun w qs es ∧ InfinitelyOften fun t => Safra.accEdge B (qs t) (es t) = true := by
  classical
  obtain ⟨c, hcX, hcR⟩ := levels_konig X (fun k q q' => Frag B w (a k) (a (k + 1)) q q' true) hs hne
  have ha : ∀ k, a k < a (k + 1) := by
    intro k
    obtain ⟨_, _, _, _, _, _, hacc⟩ := hcR k
    obtain ⟨t, h1, h2, -⟩ := hacc rfl
    omega
  -- the chosen paths
  obtain ⟨x0, hi⟩ := h0 (c 0) (hcX 0)
  let qi := Classical.choose hi
  have hi' := Classical.choose_spec hi
  let ei := Classical.choose hi'
  have hi'' := Classical.choose_spec hi'
  let qk : Nat → Nat → Nat := fun k => Classical.choose (hcR k)
  have hk' : ∀ k, ∃ es, _ := fun k => Classical.choose_spec (hcR k)
  let ek : Nat → Nat → IEdge := fun k => Classical.choose (hk' k)
  have hk : ∀ k, a k ≤ a (k + 1) ∧ qk k (a k) = c k ∧ qk k (a (k + 1)) = c (k + 1) ∧
      (∀ t, a k ≤ t → t < a (k + 1) → ek k t ∈ B.out (qk k t) ∧ (ek k t).dst = qk k (t + 1) ∧
        (ek k t).label.eval (w t) = true) ∧
      (true = true → ∃ t, a k ≤ t ∧ t < a (k + 1) ∧ Safra.accEdge B (qk k t) (ek k t) = true) :=
    fun k => Classical.choose_spec (hk' k)
  obtain ⟨-, hi0, hia, his, -⟩ := hi''
  let Q : Nat → Nat := fun t => match segOf a t with
    | none => qi t
    | some k => qk k t
  let E : Nat → IEdge := fun t => match segOf a t with
    | none => ei t
    | some k => ek k t
  have hseg := segOf_spec a ha
  refine ⟨Q, E, ⟨?_, fun t => ?_⟩, fun n => ?_⟩
  · show (match segOf a 0 with | none => qi 0 | some k => qk k 0) = B.start
    cases h : segOf a 0 with
    | none => exact hi0
    | some k =>
        obtain ⟨g1, -⟩ := (hseg 0).2 k h
        have hk0 : k = 0 := by
          rcases Nat.eq_zero_or_pos k with hk | hk
          · exact hk
          · have := mono_of_succ a ha 0 k hk; omega
        subst hk0
        have h00 : a 0 = 0 := by omega
        have e1 : qk 0 0 = c 0 := (congrArg (qk 0) h00.symm).trans (hk 0).2.1
        have e2 : qi 0 = c 0 := (congrArg qi h00.symm).trans hia
        show qk 0 0 = B.start
        rw [e1, ← e2]; exact hi0
  · cases h : segOf a t with
    | none =>
        have ht := (hseg t).1.mp h
        have hQ : Q t = qi t := by simp only [Q, h]
        have hE : E t = ei t := by simp only [E, h]
        obtain ⟨s1, s2, s3⟩ := his t (Nat.zero_le _) ht
        rw [hQ, hE]
        refine ⟨s1, ?_, s3⟩
        rw [s2]
        cases h' : segOf a (t + 1) with
        | none => simp only [Q, h']; exact rfl
        | some k =>
            obtain ⟨g1, -⟩ := (hseg (t + 1)).2 k h'
            have hk0 : k = 0 := by
              rcases Nat.eq_zero_or_pos k with hk | hk
              · exact hk
              · have := mono_of_succ a ha 0 k hk; omega
            subst hk0
            have h00 : a 0 = t + 1 := by omega
            simp only [Q, h']
            have e1 : qk 0 (t + 1) = c 0 := (congrArg (qk 0) h00.symm).trans (hk 0).2.1
            have e2 : qi (t + 1) = c 0 := (congrArg qi h00.symm).trans hia
            exact e2.trans e1.symm
    | some k =>
        obtain ⟨g1, g2⟩ := (hseg t).2 k h
        have hQ : Q t = qk k t := by simp only [Q, h]
        have hE : E t = ek k t := by simp only [E, h]
        obtain ⟨s1, s2, s3⟩ := (hk k).2.2.2.1 t g1 g2
        rw [hQ, hE]
        refine ⟨s1, ?_, s3⟩
        rw [s2]
        by_cases hlt : t + 1 < a (k + 1)
        · have := segOf_of a ha (t + 1) k (by omega) hlt
          simp only [Q, this]
        · have heq : t + 1 = a (k + 1) := by omega
          have := segOf_of a ha (t + 1) (k + 1) (by omega) (by rw [heq]; exact ha (k + 1))
          simp only [Q, this]
          rw [heq, (hk k).2.2.1, (hk (k + 1)).2.1]
  · obtain ⟨t, h1, h2, h3⟩ := (hk n).2.2.2.2 rfl
    have hs' := segOf_of a ha t n h1 h2
    refine ⟨t, by have := le_self_of_mono a ha n; omega, ?_⟩
    simp only [Q, E, hs']
    exact h3

/-! ## The run of trees -/

/-- The run of trees of `PSafra` on `w`, with the colours of its steps. -/
def DRun (B : GAut) (K : Comps) (w : IWord) (T : Nat → Tree) (col : Nat → Option Nat) : Prop :=
  T 0 = (saut B K).init ∧ ∀ t, ∃ sel, Exact (items B (T t)) (w t) sel ∧
    step B K (T t) (items B (T t)) sel = (T (t + 1), col t)

/-- The states of a tree are reached from the start. -/
theorem drun_reach (B : GAut) (K : Comps) (w : IWord) (T : Nat → Tree) (col : Nat → Option Nat)
    (hr : DRun B K w T col) : ∀ t q π, (q, π) ∈ T t → ∃ x, Frag B w 0 t B.start q x
  | 0, q, π, h => by
      rw [hr.1] at h
      simp only [saut, List.mem_singleton, Prod.mk.injEq] at h
      rw [h.1]; exact ⟨false, frag_refl B w 0 B.start⟩
  | t + 1, d, π', h => by
      obtain ⟨sel, hE, hst⟩ := hr.2 t
      have h' : (d, π') ∈ (step B K (T t) (items B (T t)) sel).1 := by rw [hst]; exact h
      obtain ⟨q, π, e, hq, he, hv, rfl⟩ := step_origin hE rfl d π' h'
      obtain ⟨x, hx⟩ := drun_reach B K w T col hr t q π hq
      exact ⟨_, frag_step B w 0 t B.start q x hx e he hv⟩

/-- The states whose path contains `b`. -/
def inBrace (b : Nat) (T : Tree) : List Nat :=
  T.filterMap fun x => if b ∈ x.2 then some x.1 else none

theorem mem_inBrace (b : Nat) (T : Tree) (q : Nat) : q ∈ inBrace b T ↔ ∃ π, (q, π) ∈ T ∧ b ∈ π := by
  simp only [inBrace, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨⟨q', π⟩, hm, hb, rfl⟩; exact ⟨π, hm, hb⟩
  · rintro ⟨π, hm, hb⟩; exact ⟨(q, π), hm, hb, rfl⟩

/-- Soundness: a run of trees that eventually emits no colour below
`2b + 1` and infinitely often colour `2b + 1` gives a run of `B` with
infinitely many accepting edges. -/
theorem sound (B : GAut) (K : Comps) (w : IWord) (T : Nat → Tree) (col : Nat → Option Nat)
    (hr : DRun B K w T col) (b t0 : Nat) (hge : ∀ t, t0 ≤ t → ColGe (col t) (2 * b + 1))
    (hinf : ∀ n, ∃ t, n ≤ t ∧ col t = some (2 * b + 1)) :
    ∃ qs es, B.IsRun w qs es ∧ InfinitelyOften fun t => Safra.accEdge B (qs t) (es t) = true := by
  classical
  -- the steps
  have hst : ∀ t, ∃ sel, Exact (items B (T t)) (w t) sel ∧
      step B K (T t) (items B (T t)) sel = (T (t + 1), col t) := hr.2
  -- the green steps
  let nextG : Nat → Nat := fun n => Classical.choose (hinf n)
  have hnext : ∀ n, n ≤ nextG n ∧ col (nextG n) = some (2 * b + 1) :=
    fun n => Classical.choose_spec (hinf n)
  let g : Nat → Nat := fun k =>
    Nat.rec (motive := fun _ => Nat) (nextG t0) (fun _ x => nextG (x + 1)) k
  have hg0 : ∀ k, t0 ≤ g k := by
    intro k
    induction k with
    | zero => exact (hnext t0).1
    | succ k ih => show t0 ≤ nextG (g k + 1); have := (hnext (g k + 1)).1; omega
  have hgg : ∀ k, g k < g (k + 1) := fun k => by
    show g k < nextG (g k + 1); have := (hnext (g k + 1)).1; omega
  have hgc : ∀ k, col (g k) = some (2 * b + 1) := by
    intro k
    cases k with
    | zero => exact (hnext t0).2
    | succ k => exact (hnext (g k + 1)).2
  -- brace `b` stays from the first green step on
  have hkeep : ∀ t, ∀ sel, Exact (items B (T t)) (w t) sel →
      step B K (T t) (items B (T t)) sel = (T (t + 1), col t) → t0 ≤ t → b < topOf (T t) →
      b ∈ used (T (t + 1)) := by
    intro t sel hE hs ht hbt
    have := (step_keep hE rfl b (by rw [hs]; exact hge t ht) hbt).1
    rw [hs] at this; exact this
  have hbt0 : b < topOf (T (g 0)) := by
    obtain ⟨sel, hE, hs⟩ := hst (g 0)
    have := colour_odd _ _ _ b (by rw [← step_snd, hs]; exact hgc 0)
    exact this.1
  have hused : ∀ n, b ∈ used (T (g 0 + 1 + n)) := by
    intro n
    induction n with
    | zero =>
        obtain ⟨sel, hE, hs⟩ := hst (g 0)
        exact hkeep _ sel hE hs (hg0 0) hbt0
    | succ n ih =>
        obtain ⟨sel, hE, hs⟩ := hst (g 0 + 1 + n)
        obtain ⟨⟨q, π⟩, hm, hb⟩ := (mem_used _ b).mp ih
        exact hkeep _ sel hE hs
          (Nat.le_trans (hg0 0) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ n)))
          (lt_topOf _ q π hm b hb)
  have hbt : ∀ t, g 0 ≤ t → b < topOf (T t) := by
    intro t ht
    rcases Nat.eq_or_lt_of_le ht with h | h
    · rw [← h]; exact hbt0
    · have := hused (t - (g 0 + 1))
      rw [show g 0 + 1 + (t - (g 0 + 1)) = t by omega] at this
      obtain ⟨⟨q, π⟩, hm, hb⟩ := (mem_used _ b).mp this
      exact lt_topOf _ q π hm b hb
  have hg0k : ∀ k, g 0 ≤ g k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => have := hgg k; omega
  -- the levels: the states in `b` after the green steps
  let X : Nat → List Nat := fun k => inBrace b (T (g k + 1))
  -- within a segment
  have hseg : ∀ k n, ∀ q π, (q, π) ∈ T (g k + 1 + n) → b ∈ π →
      ∃ p, p ∈ X k ∧ ∃ x, Frag B w (g k + 1) (g k + 1 + n) p q x ∧ (Deep b π → x = true) := by
    intro k n
    induction n with
    | zero =>
        intro q π hm hb
        refine ⟨q, (mem_inBrace b _ q).mpr ⟨π, hm, hb⟩, false, frag_refl B w _ q, fun hd => ?_⟩
        obtain ⟨sel, hE, hs⟩ := hst (g k)
        have := (step_keep hE rfl b (by rw [hs]; exact hge _ (hg0 k)) (hbt _ (hg0k k))).2.2
          (by rw [hs]; exact hgc k) q π (by rw [hs]; exact hm)
        exact absurd hd this
    | succ n ih =>
        intro d π' hm hb
        obtain ⟨sel, hE, hs⟩ := hst (g k + 1 + n)
        have hmid := (step_keep hE rfl b (by rw [hs]; exact hge _ (by have := hg0 k; omega))
          (hbt _ (by have := hg0k k; omega))).2.1 d π' (by rw [hs]; exact hm) hb
        obtain ⟨q, π, e, hq, he, hv, rfl, hbπ, hdeep⟩ := hmid
        obtain ⟨p, hp, x, hx, hxd⟩ := ih q π hq hbπ
        refine ⟨p, hp, _, frag_step B w _ _ p q x hx e he hv, fun hd => ?_⟩
        rcases hdeep (Or.inl hd) with h | h
        · simp [hxd h]
        · simp [h]
  have hlev : ∀ k q', q' ∈ X (k + 1) →
      ∃ q, q ∈ X k ∧ Frag B w (g k + 1) (g (k + 1) + 1) q q' true := by
    intro k d hd
    obtain ⟨π', hm, hb⟩ := (mem_inBrace b _ d).mp hd
    obtain ⟨sel, hE, hs⟩ := hst (g (k + 1))
    have hmid := (step_keep hE rfl b (by rw [hs]; exact hge _ (hg0 (k + 1)))
      (hbt _ (hg0k (k + 1)))).2.1 d π' (by rw [hs]; exact hm) hb
    obtain ⟨q, π, e, hq, he, hv, rfl, hbπ, hdeep⟩ := hmid
    have hgk := hgg k
    obtain ⟨p, hp, x, hx, hxd⟩ := hseg k (g (k + 1) - (g k + 1)) q π
      (by rw [show g k + 1 + (g (k + 1) - (g k + 1)) = g (k + 1) by omega]; exact hq) hbπ
    rw [show g k + 1 + (g (k + 1) - (g k + 1)) = g (k + 1) by omega] at hx
    refine ⟨p, hp, ?_⟩
    have hfr := frag_step B w _ _ p q x hx e he hv
    rcases hdeep (Or.inr (by rw [hs]; exact hgc (k + 1))) with h | h
    · simpa [hxd h] using hfr
    · simpa [h] using hfr
  obtain ⟨qs, es, hrun, hacc⟩ := buchi_of_levels B w (fun k => g k + 1) X
    (fun q hq => by
      obtain ⟨π, hm, -⟩ := (mem_inBrace b _ q).mp hq
      exact drun_reach B K w T col hr _ q π hm)
    hlev
    (fun k => by
      obtain ⟨sel, hE, hs⟩ := hst (g k)
      have := (step_keep hE rfl b (by rw [hs]; exact hge _ (hg0 k)) (hbt _ (hg0k k))).1
      rw [hs] at this
      obtain ⟨⟨q, π⟩, hm, hb⟩ := (mem_used _ b).mp this
      exact ⟨q, (mem_inBrace b _ q).mpr ⟨π, hm, hb⟩⟩)
  exact ⟨qs, es, hrun, hacc⟩

end PSafra
end Ltl2tgba
