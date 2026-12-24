/-
Module: Proofs — the proved determinization to parity automata

`determinize_correct`: for a Büchi automaton `B` (at most one acceptance
set, transition- or state-based marks), the result of
`PSafra.determinize` is a well-formed, complete, deterministic automaton
with transition-based acceptance and condition `parity min odd` over an
even number of colours that accepts exactly the words `B` accepts.
Nothing is checked at run time except the component numbers
(`compsOf_mono`, `compsOf_inner`: when the check fails, one component).

The runs of the explored automaton are the runs of trees (`DRun`) of the
symbolic automaton `saut` (`explore_runs`): the letter classes of
`Monitor.split` select exactly the enabled edges (`exact_of_split`).  By
`sound` a run of trees whose least colour seen infinitely often is odd
gives an accepting run of `B`; by `complete_red` and `complete_none` an
accepting run of `B` leaves no other case for its run of trees.  The
paths and braces are bounded because the explored automaton is finite.
The letter classes are pairwise disjoint and exploration keeps the order
of the edges (`explore_labels`), so the result is deterministic
(`determinize_det`).  `toStateBased_eAut` and `toStateBased_det`: state
based acceptance (`-S`) keeps the language for any condition, and
determinism.
-/

import Ltl2tgba.Proof.PSafraComplete
import Ltl2tgba.Proof.Generic
import Ltl2tgba.Proof.ParityCond

namespace Ltl2tgba
namespace PSafra

/-! ## Letter classes -/

theorem mem_fake (its : List (Nat × List Nat × IEdge)) (e : IEdge) :
    e ∈ fake its ↔ ∃ j y, its[j]? = some y ∧ e = ⟨j, y.2.2.label, []⟩ := by
  simp only [fake, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, -, y, hy, rfl⟩; exact ⟨j, y, hy, rfl⟩
  · rintro ⟨j, y, hy, rfl⟩
    exact ⟨j, (List.getElem?_eq_some_iff.mp hy).1, y, hy, rfl⟩

/-- A letter class selects exactly the items enabled on its letters. -/
theorem exact_of_split (its : List (Nat × List Nat × IEdge)) (x : Bdd × List Nat)
    (hx : x ∈ Monitor.split (fake its)) (v : Nat → Bool) (hv : x.1.eval v = true) :
    Exact its v x.2 := by
  intro j
  rw [(Monitor.split_ok (fake its)).1 x hx v hv j]
  constructor
  · rintro ⟨e, he, rfl, hl⟩
    obtain ⟨j', y, hy, rfl⟩ := (mem_fake its e).mp he
    exact ⟨y, hy, hl⟩
  · rintro ⟨y, hy, hl⟩
    exact ⟨⟨j, y.2.2.label, []⟩, (mem_fake its _).mpr ⟨j, y, hy, rfl⟩, rfl, hl⟩

/-! ## Runs of the symbolic automaton -/

theorem mem_succ (B : GAut) (K : Comps) (T : Tree) (z : Tree × Bdd × List Nat)
    (hz : z ∈ (saut B K).succ T) :
    ∃ x, x ∈ Monitor.split (fake (items B T)) ∧
      z = ((step B K T (items B T) x.2).1, x.1, (step B K T (items B T) x.2).2.toList) := by
  simp only [saut, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x, hx, rfl⟩

/-- A run of the symbolic automaton is a run of trees, with the colour of
each step its only mark. -/
theorem drun_of_run (B : GAut) (K : Comps) (w : IWord) (s : Nat → Tree)
    (e : Nat → Tree × Bdd × List Nat) (h : (saut B K).IsRun w s e) :
    DRun B K w s (fun t => (e t).2.2.head?) ∧ ∀ t, (e t).2.2 = ((e t).2.2.head?).toList := by
  have key : ∀ t, ∃ x, x ∈ Monitor.split (fake (items B (s t))) ∧
      e t = ((step B K (s t) (items B (s t)) x.2).1, x.1,
        (step B K (s t) (items B (s t)) x.2).2.toList) :=
    fun t => mem_succ B K (s t) (e t) (h.2 t).1
  refine ⟨⟨h.1, fun t => ?_⟩, fun t => ?_⟩
  · obtain ⟨x, hx, he⟩ := key t
    obtain ⟨-, h2, h3⟩ := h.2 t
    refine ⟨x.2, exact_of_split _ x hx (w t) (by rw [he] at h3; exact h3), ?_⟩
    have h2' : s (t + 1) = (step B K (s t) (items B (s t)) x.2).1 := by rw [← h2, he]
    have h3' : (e t).2.2.head? = (step B K (s t) (items B (s t)) x.2).2 := by
      rw [he]; exact Option.head?_toList
    show _ = (s (t + 1), (e t).2.2.head?)
    rw [h2', h3']
  · obtain ⟨x, -, he⟩ := key t
    rw [he]; simp [Option.head?_toList]

/-- The symbolic automaton has a run on every word. -/
theorem run_exists (B : GAut) (K : Comps) (w : IWord) : ∃ s e, (saut B K).IsRun w s e :=
  Monitor.run_of_inv (saut B K) w (fun _ _ => True) trivial fun i T _ => by
    obtain ⟨x, hx, hv⟩ := (Monitor.split_ok (fake (items B T))).2 (w i)
    exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, hv, trivial⟩

/-- The states of a run are explored. -/
theorem run_in_sts {σ : Type} (A : SAut σ) (sts : Array σ) (G : GAut) (hf : ExploreFacts A sts G)
    (w : IWord) (s : Nat → σ) (e : Nat → σ × Bdd × List Nat) (h : A.IsRun w s e) :
    ∀ t, ∃ q : Nat, sts[q]? = some (s t)
  | 0 => ⟨0, by rw [h.1]; exact hf.init⟩
  | t + 1 => by
      obtain ⟨q, hq⟩ := run_in_sts A sts G hf w s e h t
      obtain ⟨ed, -, -, -, hd⟩ := (hf.edges q (s t) hq).1 (e t) (h.2 t).1
      rw [(h.2 t).2.1] at hd
      exact ⟨ed.dst, hd⟩

/-! ## Bounds over the explored states -/

/-- The largest value of `f` over a list, `0` for none. -/
theorem le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (m : Nat) (x : α), x ∈ l → f x ≤ l.foldl (fun m T => max m (f T)) m
  | [], _, _, h => by simp at h
  | y :: l, m, x, h => by
      simp only [List.foldl_cons]
      have mono : ∀ (l : List α) (m : Nat), m ≤ l.foldl (fun m T => max m (f T)) m := by
        intro l
        induction l with
        | nil => intro m; exact Nat.le_refl _
        | cons z l ih => intro m; simp only [List.foldl_cons]; exact Nat.le_trans (by omega) (ih _)
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_trans (by omega) (mono l _)
      · exact le_foldl_max f l _ x h

theorem le_arr_max {α : Type} (f : α → Nat) (sts : Array α) (q : Nat) (x : α)
    (h : sts[q]? = some x) :
    f x ≤ sts.foldl (fun m T => max m (f T)) 0 := by
  rw [← Array.foldl_toList]
  exact le_foldl_max f sts.toList 0 x (by
    rw [Array.getElem?_eq_some_iff] at h
    obtain ⟨hq, rfl⟩ := h
    exact Array.getElem_mem_toList hq)

/-- The longest path of a tree. -/
def maxLen : Tree → Nat
  | [] => 0
  | x :: ts => max x.2.length (maxLen ts)

theorem le_maxLen : ∀ (T : Tree) (q : Nat) (π : List Nat), (q, π) ∈ T → π.length ≤ maxLen T
  | [], _, _, h => by simp at h
  | x :: ts, q, π, h => by
      simp only [maxLen]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · have := le_maxLen ts q π h; omega

/-! ## Acceptance -/

theorem accEdge_iff (B : GAut) (hB : B.numSets ≤ 1) (q : Nat) (e : IEdge) :
    Safra.accEdge B q e = true ↔ ∀ j, j < B.numSets → j ∈ e.marks ∨ j ∈ B.marksOf q := by
  unfold Safra.accEdge
  by_cases h0 : B.numSets = 0
  · simp [h0]
  · have h1 : B.numSets = 1 := by omega
    simp only [h1, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | h) j hj
      · omega
      · exact Or.inl (by rw [show j = 0 by omega]; exact h)
      · exact Or.inr (by rw [show j = 0 by omega]; exact h)
    · intro h
      rcases h 0 (by omega) with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

theorem buchi_accepts (B : GAut) (hB : B.numSets ≤ 1) (w : IWord) :
    B.Accepts w ↔ ∃ qs es, B.IsRun w qs es ∧
      InfinitelyOften fun t => Safra.accEdge B (qs t) (es t) = true := by
  constructor
  · rintro ⟨qs, es, hr, hacc⟩
    refine ⟨qs, es, hr, ?_⟩
    by_cases h0 : B.numSets = 0
    · intro n; exact ⟨n, Nat.le_refl _, by simp [Safra.accEdge, h0]⟩
    · intro n
      obtain ⟨m, hm, h⟩ := hacc 0 (by omega) n
      refine ⟨m, hm, (accEdge_iff B hB _ _).mpr fun j hj => ?_⟩
      rw [show j = 0 by omega]; exact h
  · rintro ⟨qs, es, hr, hacc⟩
    refine ⟨qs, es, hr, fun j hj n => ?_⟩
    obtain ⟨m, hm, h⟩ := hacc n
    exact ⟨m, hm, (accEdge_iff B hB _ _).mp h j hj⟩

/-- Colours that are each seen finitely often are eventually not seen. -/
theorem ev_ge_col (col : Nat → Option Nat) :
    ∀ c, (∀ j, j < c → ¬ InfinitelyOften fun t => col t = some j) →
      ∃ t0, ∀ t, t0 ≤ t → ColGe (col t) c
  | 0, _ => ⟨0, fun _ _ _ _ => Nat.zero_le _⟩
  | c + 1, h => by
      obtain ⟨t1, h1⟩ := ev_ge_col col c (fun j hj => h j (by omega))
      have hc := h c (by omega)
      simp only [InfinitelyOften, Classical.not_forall, not_exists, not_and] at hc
      obtain ⟨t2, h2⟩ := hc
      refine ⟨max t1 t2, fun t ht k hk => ?_⟩
      have := h1 t (by omega) k hk
      rcases Nat.eq_or_lt_of_le this with he | hl
      · exact absurd (he ▸ hk) (h2 t (by omega))
      · omega

/-! ## The components -/

theorem compsOf_mono (B : GAut) :
    ∀ q e, e ∈ B.out q → (compsOf B).of e.dst ≤ (compsOf B).of q := by
  intro q e he
  unfold compsOf Comps.of
  simp only
  split
  · rename_i hok
    have hq := B.lt_of_mem_out he
    simp only [monoOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
    exact hok q hq e he
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> split <;> simp

theorem compsOf_inner (B : GAut) :
    ∀ q e, e ∈ B.out q → (compsOf B).of e.dst = (compsOf B).of q →
      Safra.accEdge B q e = true → (compsOf B).accOf ((compsOf B).of q) = true := by
  intro q e he hc ha
  have hq := B.lt_of_mem_out he
  generalize hC : (if monoOk B (Acc.components B) = true then Acc.components B
    else Array.replicate B.numStates 0) = C
  have hof : ∀ p, (compsOf B).of p = C.getD p 0 := by
    intro p; unfold compsOf Comps.of; simp only [hC]
  have hacc : ∀ c, (compsOf B).accOf c =
      ((List.range (C.foldl (fun m c => max m (c + 1)) 0 + 1)).toArray.map
        (innerAcc B C)).getD c false := by
    intro c; unfold compsOf Comps.accOf; simp only [hC]
  simp only [hof] at hc ⊢
  rw [hacc]
  have hlt : C.getD q 0 < C.foldl (fun m c => max m (c + 1)) 0 + 1 := by
    rw [Array.getD_eq_getD_getElem?]
    cases h : C[q]? with
    | none => simp
    | some c =>
        have := le_arr_max (fun c => c + 1) C q c h
        simp only [Option.getD_some]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some, innerAcc, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq]
  exact ⟨q, hq, rfl, e, he, hc, ha⟩

/-! ## The result -/

theorem numColours_even (sts : Array Tree) : numColours sts % 2 = 0 := by
  unfold numColours; omega

theorem colour_le (sts : Array Tree) (q : Nat) (T : Tree) (hq : sts[q]? = some T)
    (its : List (Nat × List Nat × IEdge)) (B : GAut) (K : Comps) (sel : List Nat) (c : Nat)
    (h : (step B K T its sel).2 = some c) : c < numColours sts := by
  rw [step_snd] at h
  have := colour_lt _ _ _ c h
  have := le_arr_max topOf sts q T hq
  unfold numColours; omega

/-- The proved determinization: a well-formed, complete automaton with
condition `parity min odd` over an even number of colours that accepts
the words of the Büchi automaton `B`. -/
theorem determinize_spec (B : GAut) (hB : B.numSets ≤ 1) (limit : Nat) (P : EAut)
    (h : determinize B limit = .ok P) :
    (∀ w, P.Accepts w ↔ B.Accepts w) ∧ P.aut.WF ∧ P.aut.Complete ∧ P.aut.stateBased = false ∧
      P.acc = AccCond.parity false true P.aut.numSets ∧ P.aut.numSets % 2 = 0 := by
  classical
  unfold determinize at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts, G⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    let K := compsOf B
    have hmono := compsOf_mono B
    have hinner := compsOf_inner B
    obtain ⟨hf, hsb⟩ := explore_facts (saut B K) limit false sts G hr
    let k := numColours sts
    have hsize : G.numStates = sts.size := hf.size
    -- the colours of an explored state are below `k`
    have hcolk : ∀ (q : Nat) (T : Tree), sts[q]? = some T → ∀ z, z ∈ (saut B K).succ T →
        ∀ m, m ∈ z.2.2 → m < k := by
      intro q T hq z hz m hm
      obtain ⟨x, -, rfl⟩ := mem_succ B K T z hz
      simp only [Option.mem_toList] at hm
      exact colour_le sts q T hq _ B K _ m hm
    refine ⟨fun w => ?_, ?_, ?_, hsb, rfl, numColours_even sts⟩
    · -- the language
      show (∃ q e, G.IsRun w q e ∧ (AccCond.parity false true k).Holds (G.Visits q e)) ↔ _
      rw [explore_runs (saut B K) sts G hf (fun V => (AccCond.parity false true k).Holds V) w]
      have hvis : ∀ (s : Nat → Tree) (e : Nat → Tree × Bdd × List Nat) (j : Nat),
          (saut B K).IsRun w s e →
          ((saut B K).Visits s e j ↔ InfinitelyOften fun t => (e t).2.2.head? = some j) := by
        intro s e j hrun
        have h2 := (drun_of_run B K w s e hrun).2
        unfold SAut.Visits InfinitelyOften
        simp only [saut, List.not_mem_nil, or_false]
        constructor
        · intro hh n; obtain ⟨m, hm, hj⟩ := hh n
          rw [h2 m, Option.mem_toList] at hj; exact ⟨m, hm, hj⟩
        · intro hh n; obtain ⟨m, hm, hj⟩ := hh n
          refine ⟨m, hm, ?_⟩; rw [h2 m, Option.mem_toList]; exact hj
      rw [buchi_accepts B hB w]
      constructor
      · rintro ⟨s, e, hrun, hacc⟩
        obtain ⟨hd, -⟩ := drun_of_run B K w s e hrun
        rw [AccCond.holds_parity_min] at hacc
        obtain ⟨c, hck, hlow, hat, hodd⟩ := hacc
        have hcK : c < k := by
          rcases Nat.eq_or_lt_of_le hck with he | hl
          · have := numColours_even sts
            rw [he] at hodd; simp at hodd; omega
          · exact hl
        obtain ⟨t0, h0⟩ := ev_ge_col (fun t => (e t).2.2.head?) c
          (fun j hj hinf => hlow j hj ((hvis s e j hrun).mpr hinf))
        have hc := (hvis s e c hrun).mp (hat hcK)
        have hb : c = 2 * (c / 2) + 1 := by simp at hodd; omega
        rw [hb] at h0 hc
        exact sound B K w s _ hd (c / 2) t0 h0 (fun n => by
          obtain ⟨m, hm, hj⟩ := hc n; exact ⟨m, hm, hj⟩)
      · rintro ⟨qs, es, hrun, hacc⟩
        obtain ⟨s, e, hsr⟩ := run_exists B K w
        refine ⟨s, e, hsr, ?_⟩
        obtain ⟨hd, -⟩ := drun_of_run B K w s e hsr
        have hin := run_in_sts (saut B K) sts G hf w s e hsr
        let L := sts.foldl (fun m T => max m (maxLen T)) 0
        let M := sts.foldl (fun m T => max m (topOf T)) 0
        have hL : ∀ t q π, (q, π) ∈ s t → π.length ≤ L := by
          intro t q π hm
          obtain ⟨p, hp⟩ := hin t
          exact Nat.le_trans (le_maxLen _ q π hm) (le_arr_max maxLen sts p _ hp)
        have hM : ∀ t, topOf (s t) ≤ M := fun t => by
          obtain ⟨p, hp⟩ := hin t
          exact le_arr_max topOf sts p _ hp
        -- the colours are below `k`
        have hlt : ∀ t c, (e t).2.2.head? = some c → c < k := by
          intro t c hc
          obtain ⟨p, hp⟩ := hin t
          have := (drun_of_run B K w s e hsr).2 t
          refine hcolk p (s t) hp (e t) (hsr.2 t).1 c ?_
          rw [this, Option.mem_toList]; exact hc
        have hflip := AccCond.holds_parity_min_flip (fun j => (saut B K).Visits s e j) false k
        simp only [Bool.not_false] at hflip
        rw [hflip]
        intro hev
        rw [AccCond.holds_parity_min] at hev
        obtain ⟨c, hck, hlow, hat, heven⟩ := hev
        obtain ⟨t0, h0⟩ := ev_ge_col (fun t => (e t).2.2.head?) c
          (fun j hj hinf => hlow j hj ((hvis s e j hsr).mpr hinf))
        rcases Nat.eq_or_lt_of_le hck with he | hl
        · -- no colour from `t0` on
          refine complete_none B K w s _ qs es hd hrun hacc hmono hinner L M hL hM t0
            (fun t ht => ?_)
          cases hc : (e t).2.2.head? with
          | none => rfl
          | some c' =>
              have := h0 t ht c' hc
              have := hlt t c' hc
              omega
        · have hc := (hvis s e c hsr).mp (hat hl)
          have hb : c = 2 * (c / 2) := by simp at heven; omega
          rw [hb] at h0 hc
          exact complete_red B K w s _ qs es hd hrun hacc hmono hinner L hL (c / 2) t0 h0
            (fun n => by
            obtain ⟨m, hm, hj⟩ := hc n; exact ⟨m, hm, hj⟩)
    · -- well-formedness
      refine ⟨?_, hf.marksSize.trans hsize.symm, fun q e he => ?_, fun q m hmq => ?_, fun _ q => ?_⟩
      · show G.start < G.numStates
        rw [hf.start, hsize]; exact (Array.getElem?_eq_some_iff.mp hf.init).1
      · have hq := G.lt_of_mem_out he
        obtain ⟨T, hT⟩ : ∃ T, sts[q]? = some T := ⟨_, Array.getElem?_eq_getElem (hsize ▸ hq)⟩
        obtain ⟨x, hx, -, hmk, hd⟩ := (hf.edges q T hT).2 e he
        refine ⟨hsize ▸ (Array.getElem?_eq_some_iff.mp hd).1, fun m hmm => ?_, fun hb => ?_⟩
        · exact hcolk q T hT x hx m (hmk ▸ hmm)
        · rw [hsb] at hb; cases hb
      · have hmq : m ∈ G.marksOf q := hmq
        have hq := G.lt_of_mem_marks (hf.marksSize.trans hsize.symm) hmq
        obtain ⟨T, hT⟩ : ∃ T, sts[q]? = some T := ⟨_, Array.getElem?_eq_getElem (hsize ▸ hq)⟩
        rw [hf.marks q T hT] at hmq
        simp [saut] at hmq
      · by_cases hq : q < G.numStates
        · obtain ⟨T, hT⟩ : ∃ T, sts[q]? = some T := ⟨_, Array.getElem?_eq_getElem (hsize ▸ hq)⟩
          show G.marksOf q = []
          rw [hf.marks q T hT]; rfl
        · show G.marksOf q = []
          cases hmq : G.marksOf q with
          | nil => rfl
          | cons m _ =>
              exact absurd (G.lt_of_mem_marks (hf.marksSize.trans hsize.symm)
                (m := m) (by rw [hmq]; exact List.mem_cons_self ..)) hq
    · -- completeness
      intro q hq v
      obtain ⟨T, hT⟩ : ∃ T, sts[q]? = some T :=
        ⟨_, Array.getElem?_eq_getElem (hsize ▸ (show q < G.numStates from hq))⟩
      obtain ⟨x, hx, hv⟩ := (Monitor.split_ok (fake (items B T))).2 v
      obtain ⟨ed, hed, hl, -, -⟩ := (hf.edges q T hT).1 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
      exact ⟨ed, hed, by rw [hl]; exact hv⟩

/-! ## State-based acceptance with any condition -/

theorem io_succ (p : Nat → Prop) : InfinitelyOften (fun i => p (i + 1)) ↔ InfinitelyOften p := by
  constructor
  · intro h n; obtain ⟨m, hm, hp⟩ := h n; exact ⟨m + 1, by omega, hp⟩
  · intro h n; obtain ⟨m, hm, hp⟩ := h (n + 1)
    exact ⟨m - 1, by omega, show p (m - 1 + 1) by rw [show m - 1 + 1 = m by omega]; exact hp⟩

/-- Remembering the marks of the incoming edge in the state keeps the runs
and the sets they visit, for any condition. -/
theorem stateBased_runs (A : GAut) (htr : ∀ q, A.marksOf q = [])
    (hb : ∀ q e, e ∈ A.out q → ∀ m, m ∈ e.marks → m < A.numSets) (P : (Nat → Prop) → Prop)
    (w : IWord) :
    (∃ s e, (stateBasedSAut A).IsRun w s e ∧ P ((stateBasedSAut A).Visits s e)) ↔
      (∃ q e, A.IsRun w q e ∧ P (A.Visits q e)) := by
  classical
  constructor
  · rintro ⟨s, E, ⟨hs0, hrun⟩, hacc⟩
    have hex : ∀ i, ∃ ed, ed ∈ A.out (s i).1 ∧ ((ed.dst, ed.marks), ed.label, []) = E i := by
      intro i; exact List.mem_map.mp (hrun i).1
    let ED : Nat → IEdge := fun i => Classical.choose (hex i)
    have hED : ∀ i, _ := fun i => Classical.choose_spec (hex i)
    have hnext : ∀ i, s (i + 1) = ((ED i).dst, (ED i).marks) := by
      intro i; rw [← (hrun i).2.1, ← (hED i).2]
    refine ⟨fun i => (s i).1, ED, ⟨by show (s 0).1 = A.start; rw [hs0]; rfl,
      fun i => ⟨(hED i).1, by show (ED i).dst = (s (i + 1)).1; rw [hnext], ?_⟩⟩, ?_⟩
    · have := (hrun i).2.2; rw [← (hED i).2] at this; exact this
    · have hv : (stateBasedSAut A).Visits s E = A.Visits (fun i => (s i).1) ED := by
        funext j
        apply propext
        unfold SAut.Visits GAut.Visits
        rw [← io_succ]
        have : ∀ i, (j ∈ (E (i + 1)).2.2 ∨ j ∈ (stateBasedSAut A).smarks (s (i + 1))) ↔
            (j ∈ (ED i).marks ∨ j ∈ A.marksOf (s i).1) := by
          intro i
          have e1 : (E (i + 1)).2.2 = [] := (congrArg (fun z => z.2.2) (hED (i + 1)).2).symm
          have e2 : (s (i + 1)).2 = (ED i).marks := congrArg Prod.snd (hnext i)
          rw [e1, show (stateBasedSAut A).smarks (s (i + 1)) =
            (s (i + 1)).2.filter (fun m => decide (m < A.numSets)) from rfl, e2, htr]
          simp only [List.not_mem_nil, false_or, or_false, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.1, fun h => ⟨h, hb _ _ (hED i).1 j h⟩⟩
        exact ⟨fun h n => by obtain ⟨m, hm, hp⟩ := h n; exact ⟨m, hm, (this m).mp hp⟩,
          fun h n => by obtain ⟨m, hm, hp⟩ := h n; exact ⟨m, hm, (this m).mpr hp⟩⟩
      rw [← hv]; exact hacc
  · rintro ⟨q, ED, ⟨hq0, hrun⟩, hacc⟩
    let s : Nat → Nat × List Nat := fun i =>
      match i with
      | 0 => (A.start, [])
      | i + 1 => ((ED i).dst, (ED i).marks)
    have hs1 : ∀ i, (s i).1 = q i := by
      intro i
      cases i with
      | zero => exact hq0.symm
      | succ i => exact (hrun i).2.1
    let E : Nat → (Nat × List Nat) × Bdd × List Nat := fun i => (s (i + 1), (ED i).label, [])
    refine ⟨s, E, ⟨rfl, fun i => ⟨?_, rfl, (hrun i).2.2⟩⟩, ?_⟩
    · exact List.mem_map.mpr ⟨ED i, by rw [hs1]; exact (hrun i).1, rfl⟩
    · have hv : (stateBasedSAut A).Visits s E = A.Visits q ED := by
        funext j
        apply propext
        unfold SAut.Visits GAut.Visits
        rw [← io_succ]
        have : ∀ i, (j ∈ (E (i + 1)).2.2 ∨ j ∈ (stateBasedSAut A).smarks (s (i + 1))) ↔
            (j ∈ (ED i).marks ∨ j ∈ A.marksOf (q i)) := by
          intro i
          rw [htr]
          simp only [E, s, stateBasedSAut, List.not_mem_nil, false_or, or_false, List.mem_filter,
            decide_eq_true_eq]
          exact ⟨fun h => h.1, fun h => ⟨h, hb _ _ (hrun i).1 j h⟩⟩
        exact ⟨fun h n => by obtain ⟨m, hm, hp⟩ := h n; exact ⟨m, hm, (this m).mp hp⟩,
          fun h n => by obtain ⟨m, hm, hp⟩ := h n; exact ⟨m, hm, (this m).mpr hp⟩⟩
      rw [hv]; exact hacc

/-- State-based acceptance (`toStateBased`) for an automaton with
transition-based acceptance and any condition keeps the language. -/
theorem toStateBased_eAut (P : EAut) (hwf : P.aut.WF) (htr : P.aut.stateBased = false)
    (limit : Nat) (S : GAut) (h : toStateBased P.aut limit = .ok S) :
    (∀ w, (⟨S, P.acc⟩ : EAut).Accepts w ↔ P.Accepts w) ∧ S.WF ∧ S.stateBased = true ∧
      S.numSets = P.aut.numSets := by
  obtain ⟨-, hn, hswf, hsb⟩ := toStateBased_spec P.aut limit S hwf htr h
  refine ⟨fun w => ?_, hswf, hsb, hn⟩
  unfold toStateBased at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts, G⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hf := (explore_facts _ limit true sts G hr).1
    show (∃ q e, G.IsRun w q e ∧ P.acc.Holds (G.Visits q e)) ↔ _
    rw [explore_runs _ sts G hf (fun V => P.acc.Holds V) w]
    show _ ↔ ∃ q e, P.aut.IsRun w q e ∧ P.acc.Holds (P.aut.Visits q e)
    exact stateBased_runs P.aut (hwf.trans htr) (fun q e he => (hwf.edges q e he).2.1)
      (fun V => P.acc.Holds V) w

/-! ## Determinism -/

/-- Two labels hold on no common letter. -/
def Disj (a b : Bdd) : Prop := ∀ v, ¬ (a.eval v = true ∧ b.eval v = true)

theorem splitStep_disj (cls : List (Bdd × List Nat)) (e : IEdge)
    (h : cls.Pairwise fun x y => Disj x.1 y.1) :
    (Monitor.splitStep cls e).Pairwise fun x y => Disj x.1 y.1 := by
  unfold Monitor.splitStep
  -- each part implies its class
  have hsub : ∀ (x z : Bdd × List Nat),
      z ∈ ((if x.1.and e.label = Bdd.ff then [] else [(x.1.and e.label, e.dst :: x.2)]) ++
      (if x.1.andNot e.label = Bdd.ff then [] else [(x.1.andNot e.label, x.2)]) :
        List (Bdd × List Nat)) →
      ∀ v, z.1.eval v = true → x.1.eval v = true := by
    intro x z hz v hv
    rcases List.mem_append.mp hz with hz | hz <;> (split at hz <;> simp at hz) <;> subst hz
    · rw [Bdd.eval_and] at hv; simp at hv; exact hv.1
    · rw [Bdd.eval_andNot] at hv; simp at hv; exact hv.1
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, h.imp_of_mem fun {x y} _ _ hxy z hz z' hz' v ⟨h1, h2⟩ =>
    hxy v ⟨hsub x z hz v h1, hsub y z' hz' v h2⟩⟩
  rw [List.pairwise_append]
  refine ⟨by split <;> simp, by split <;> simp, fun z hz z' hz' v ⟨h1, h2⟩ => ?_⟩
  split at hz <;> simp at hz
  split at hz' <;> simp at hz'
  subst hz; subst hz'
  rw [Bdd.eval_and] at h1; rw [Bdd.eval_andNot] at h2
  simp at h1 h2
  rw [h1.2] at h2; simp at h2

/-- The letter classes are disjoint. -/
theorem split_disj (es : List IEdge) :
    (Monitor.split es).Pairwise fun x y => Disj x.1 y.1 := by
  unfold Monitor.split
  suffices ∀ (es : List IEdge) (cls : List (Bdd × List Nat)),
      cls.Pairwise (fun x y => Disj x.1 y.1) →
      (es.foldl Monitor.splitStep cls).Pairwise fun x y => Disj x.1 y.1 from
    this es _ (List.pairwise_singleton _ _)
  intro es
  induction es with
  | nil => intro cls h; exact h
  | cons e es ih => intro cls h; exact ih _ (splitStep_disj cls e h)

theorem numberEdges_labels {σ : Type} [BEq σ] [Hashable σ] :
    ∀ (cs : List (σ × Bdd × List Nat)) (sts : Array σ) (idx : Std.HashMap σ Nat),
      (numberEdges cs sts idx).2.2.map (·.label) = cs.map (·.2.1)
  | [], _, _ => by simp [numberEdges]
  | (s, lab, m) :: rest, sts, idx => by
      unfold numberEdges
      split
      · simp [numberEdges_labels rest sts idx]
      · simp [numberEdges_labels rest (sts.push s) (idx.insert s sts.size)]

/-- The labels of the explored edges of each state, in order. -/
def LabInv {σ : Type} (A : SAut σ) (sts : Array σ) (out : Array (List IEdge)) : Prop :=
  ∀ (q : Nat) (es : List IEdge), out[q]? = some es →
    ∃ s, sts[q]? = some s ∧ es.map (·.label) = (A.succ s).map (·.2.1)

theorem exploreLoop_labels {σ : Type} [BEq σ] [LawfulBEq σ] [Hashable σ] (A : SAut σ) :
    ∀ (fuel : Nat) (sts : Array σ) (idx : Std.HashMap σ Nat) (out : Array (List IEdge))
      (sts' : Array σ) (out' : Array (List IEdge)),
      IdxOk sts idx → LabInv A sts out →
      exploreLoop A fuel sts idx out = .ok (sts', out') → LabInv A sts' out'
  | 0, _, _, _, _, _, _, _, h => by simp [exploreLoop] at h
  | fuel + 1, sts, idx, out, sts', out', hok, hinv, h => by
      unfold exploreLoop at h
      split at h
      · rename_i hlt
        obtain ⟨h1, h2, -⟩ := numberEdges_spec (A.succ sts[out.size]) sts idx hok
        refine exploreLoop_labels A fuel _ _ _ sts' out' h1 (fun q es hq => ?_) h
        rw [Array.getElem?_push] at hq
        split at hq
        · rename_i hqe
          cases hq
          subst hqe
          exact ⟨sts[out.size], h2 _ _ (Array.getElem?_eq_getElem hlt), numberEdges_labels _ _ _⟩
        · obtain ⟨s, hs, hc⟩ := hinv q es hq
          exact ⟨s, h2 _ _ hs, hc⟩
      · cases h; exact hinv

/-- Exploration keeps the labels of the edges of every state, in order. -/
theorem explore_labels {σ : Type} [BEq σ] [LawfulBEq σ] [Hashable σ] (A : SAut σ) (limit : Nat)
    (sb : Bool) (sts : Array σ) (G : GAut) (h : explore A limit sb = .ok (sts, G)) (q : Nat) :
    (G.out q).map (·.label) = [] ∨
      ∃ s, sts[q]? = some s ∧ (G.out q).map (·.label) = (A.succ s).map (·.2.1) := by
  unfold explore at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts0, out0⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hok : IdxOk #[A.init] ((∅ : Std.HashMap σ Nat).insert A.init 0) := by
      intro t n ht
      rw [Std.HashMap.getElem?_insert] at ht
      split at ht
      · rename_i hst; cases ht; rw [beq_iff_eq] at hst; subst hst; rfl
      · simp at ht
    have hinv := exploreLoop_labels A limit _ _ _ _ _ hok (fun q es hq => by simp at hq) hr
    simp only [GAut.out, Array.getD_eq_getD_getElem?]
    cases hq : out0[q]? with
    | none => exact Or.inl rfl
    | some es =>
        obtain ⟨s, hs, he⟩ := hinv q es hq
        exact Or.inr ⟨s, hs, by simpa using he⟩

/-- An automaton whose edges of every state are pairwise disjoint is
deterministic. -/
def DetOut (A : GAut) : Prop :=
  ∀ q, (A.out q).Pairwise fun e e' => Disj e.label e'.label

theorem detOut_of_labels (l : List IEdge) (ls : List Bdd) (hl : l.map (·.label) = ls)
    (hd : ls.Pairwise Disj) : l.Pairwise fun e e' => Disj e.label e'.label := by
  rw [← hl, List.pairwise_map] at hd; exact hd

/-- The proved determinization is deterministic. -/
theorem determinize_det (B : GAut) (limit : Nat) (P : EAut) (h : determinize B limit = .ok P) :
    DetOut P.aut := by
  unfold determinize at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts, G⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro q
    show (G.out q).Pairwise _
    rcases explore_labels (saut B (compsOf B)) limit false sts G hr q with he | ⟨T, -, he⟩
    · have : G.out q = [] := by simpa using he
      rw [this]; exact List.Pairwise.nil
    · refine detOut_of_labels _ _ he ?_
      simp only [saut, List.map_map, Function.comp_def]
      have := split_disj (fake (items B T))
      rw [← List.pairwise_map (f := fun x : Bdd × List Nat => x.1)] at this
      exact this

/-- State-based acceptance keeps determinism. -/
theorem toStateBased_det (A : GAut) (hd : DetOut A) (limit : Nat) (S : GAut)
    (h : toStateBased A limit = .ok S) : DetOut S := by
  unfold toStateBased at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨sts, G⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro q
    rcases explore_labels (stateBasedSAut A) limit true sts G hr q with he | ⟨s, -, he⟩
    · have : G.out q = [] := by simpa using he
      rw [this]; exact List.Pairwise.nil
    · refine detOut_of_labels _ _ he ?_
      simp only [stateBasedSAut, List.map_map, Function.comp_def]
      have := hd s.1
      rw [← List.pairwise_map (f := fun e : IEdge => e.label)] at this
      exact this

/-- The proved determinization, all its properties: the language of the
Büchi automaton `B`, well-formed, complete, deterministic, transition-based
acceptance `parity min odd` over an even number of colours. -/
theorem determinize_correct (B : GAut) (hB : B.numSets ≤ 1) (limit : Nat) (P : EAut)
    (h : determinize B limit = .ok P) :
    (∀ w, P.Accepts w ↔ B.Accepts w) ∧ P.aut.WF ∧ P.aut.Complete ∧ DetOut P.aut ∧
      P.aut.stateBased = false ∧ P.acc = AccCond.parity false true P.aut.numSets ∧
      P.aut.numSets % 2 = 0 := by
  obtain ⟨a, b, c, d, e, f⟩ := determinize_spec B hB limit P h
  exact ⟨a, b, c, determinize_det B limit P h, d, e, f⟩

end PSafra
end Ltl2tgba
