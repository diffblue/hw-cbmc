/-
Module: Proofs — exploration does not give up on small automata

`explore_ok`: when the initial state of a symbolic automaton lies in a
list `S` that contains the destinations of the edges of each of its
members, and `S` has fewer than `limit` elements, `explore A limit`
succeeds, its states are members of `S`, and the explicit automaton has
at most `S.length` states.  The breadth-first search numbers each state
once (the hash index stays complete, so the state array has no
duplicates), and it processes one state per unit of fuel.

`explore_ok_nat` is the special case of automata over the states of an
explicit automaton with `n` states, mapped by some `f` (quotients and
restrictions): at most `n` states.
-/

import Std.Data.HashMap.Lemmas
import Ltl2tgba.Proof.Explore

namespace Ltl2tgba

variable {σ : Type}

/-- Every state of the array is in the index. -/
def IdxFull [BEq σ] [Hashable σ] (sts : Array σ) (idx : Std.HashMap σ Nat) : Prop :=
  ∀ s, s ∈ sts.toList → (idx[s]?).isSome = true

/-- The invariant of the search: a consistent and complete index, no
duplicate states, all states in `S`. -/
structure ExpGood [BEq σ] [Hashable σ] (S : List σ) (sts : Array σ) (idx : Std.HashMap σ Nat) :
    Prop where
  ok : IdxOk sts idx
  full : IdxFull sts idx
  nodup : sts.toList.Nodup
  sub : ∀ s, s ∈ sts.toList → s ∈ S

theorem idxOk_push [BEq σ] [LawfulBEq σ] [Hashable σ] {sts : Array σ} {idx : Std.HashMap σ Nat}
    (hok : IdxOk sts idx) (s : σ) : IdxOk (sts.push s) (idx.insert s sts.size) := by
  intro t n ht
  rw [Std.HashMap.getElem?_insert] at ht
  split at ht
  · rename_i hst
    cases ht
    rw [beq_iff_eq] at hst
    subst hst
    simp
  · exact ext_push sts s n t (hok t n ht)

theorem good_push [BEq σ] [LawfulBEq σ] [Hashable σ] {S : List σ} {sts : Array σ}
    {idx : Std.HashMap σ Nat} (hg : ExpGood S sts idx) (s : σ) (hs : s ∈ S)
    (hn : idx[s]? = none) : ExpGood S (sts.push s) (idx.insert s sts.size) := by
  have hnot : s ∉ sts.toList := fun h => by
    have := hg.full s h; rw [hn] at this; cases this
  refine ⟨idxOk_push hg.ok s, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rw [Std.HashMap.getElem?_insert]
    split
    · rfl
    · rename_i hst
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact hg.full t ht
      · exact absurd (beq_self_eq_true t) hst
  · rw [Array.toList_push]
    exact List.nodup_append.mpr ⟨hg.nodup, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun a ha b hb hab => by rw [List.mem_singleton] at hb; subst hb; subst hab; exact hnot ha⟩
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hg.sub t ht
    · exact hs

theorem numberEdges_good [BEq σ] [LawfulBEq σ] [Hashable σ] (S : List σ) :
    ∀ (cs : List (σ × Bdd × List Nat)) (sts : Array σ) (idx : Std.HashMap σ Nat),
      ExpGood S sts idx → (∀ x, x ∈ cs → x.1 ∈ S) →
      ExpGood S (numberEdges cs sts idx).1 (numberEdges cs sts idx).2.1
  | [], sts, idx, hg, _ => by simp only [numberEdges]; exact hg
  | (s, lab, m) :: rest, sts, idx, hg, hcs => by
      unfold numberEdges
      split
      · exact numberEdges_good S rest sts idx hg fun x hx => hcs x (List.mem_cons_of_mem _ hx)
      · rename_i hn
        exact numberEdges_good S rest _ _ (good_push hg s (hcs _ (List.mem_cons_self ..)) hn)
          fun x hx => hcs x (List.mem_cons_of_mem _ hx)

theorem exploreLoop_ok [BEq σ] [LawfulBEq σ] [Hashable σ] (A : SAut σ) (S : List σ)
    (hcl : ∀ s, s ∈ S → ∀ x, x ∈ A.succ s → x.1 ∈ S) :
    ∀ (fuel : Nat) (sts : Array σ) (idx : Std.HashMap σ Nat) (out : Array (List IEdge)),
      ExpGood S sts idx → out.size ≤ sts.size → S.length < fuel + out.size →
      ∃ sts' out', exploreLoop A fuel sts idx out = .ok (sts', out') ∧ out'.size = sts'.size ∧
        (∀ s, s ∈ sts'.toList → s ∈ S) ∧ sts'.toList.Nodup
  | 0, sts, _, out, hg, hle, hlen => by
      have := List.Nodup.length_le_of_subset hg.nodup hg.sub
      rw [Array.length_toList] at this
      omega
  | fuel + 1, sts, idx, out, hg, hle, hlen => by
      unfold exploreLoop
      split
      · rename_i hlt
        have hs : sts[out.size] ∈ S := hg.sub _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
        have hg' := numberEdges_good S (A.succ sts[out.size]) sts idx hg (hcl _ hs)
        have hext := (numberEdges_spec (A.succ sts[out.size]) sts idx hg.ok).2.1
        have hsz := ext_size hext
        exact exploreLoop_ok A S hcl fuel _ _ _ hg' (by rw [Array.size_push]; omega)
          (by rw [Array.size_push]; omega)
      · exact ⟨sts, out, rfl, by omega, hg.sub, hg.nodup⟩

/-- Exploration succeeds when the reachable states lie in a list `S`
closed under edges with fewer than `limit` elements; the result has at
most `S.length` states, all from `S`. -/
theorem explore_ok [BEq σ] [LawfulBEq σ] [Hashable σ] (A : SAut σ) (S : List σ) (limit : Nat)
    (sb : Bool) (hinit : A.init ∈ S) (hcl : ∀ s, s ∈ S → ∀ x, x ∈ A.succ s → x.1 ∈ S)
    (hlim : S.length < limit) :
    ∃ sts G, explore A limit sb = .ok (sts, G) ∧ G.numStates ≤ S.length ∧
      ∀ s, s ∈ sts.toList → s ∈ S := by
  have hg : ExpGood S #[A.init] ((∅ : Std.HashMap σ Nat).insert A.init 0) := by
    have := good_push (S := S) (sts := #[]) (idx := ∅)
      ⟨fun _ _ h => by simp at h, fun _ h => absurd h List.not_mem_nil, List.nodup_nil,
        fun _ h => absurd h List.not_mem_nil⟩ A.init hinit (by simp)
    simpa using this
  obtain ⟨sts', out', hloop, hsize, hsub, hnd⟩ :=
    exploreLoop_ok A S hcl limit _ _ #[] hg (by simp) (by simpa using hlim)
  refine ⟨sts', GAut.mk 0 out' (sts'.map A.smarks) A.numSets sb, ?_, ?_, hsub⟩
  · simp [explore, hloop, bind, Except.bind, pure, Except.pure]
  · show out'.size ≤ S.length
    have := List.Nodup.length_le_of_subset hnd hsub
    rw [Array.length_toList] at this
    omega

/-- `explore_ok` for symbolic automata whose states are images by `f` of
the states `q < n` of an explicit automaton. -/
theorem explore_ok_nat (A : SAut Nat) (n limit : Nat) (sb : Bool) (f : Nat → Nat)
    (hinit : ∃ q, q < n ∧ A.init = f q)
    (hcl : ∀ s x, x ∈ A.succ s → ∃ q, q < n ∧ x.1 = f q) (hlim : n < limit) :
    ∃ sts G, explore A limit sb = .ok (sts, G) ∧ G.numStates ≤ n := by
  have hmem : ∀ q, q < n → f q ∈ (List.range n).map f :=
    fun q hq => List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
  obtain ⟨q0, hq0, he⟩ := hinit
  obtain ⟨sts, G, h, hG, _⟩ := explore_ok A ((List.range n).map f) limit sb
    (he ▸ hmem q0 hq0) (fun _ _ x hx => by
      obtain ⟨q, hq, he⟩ := hcl _ x hx
      exact he ▸ hmem q hq) (by simpa using hlim)
  exact ⟨sts, G, h, by simpa using hG⟩

end Ltl2tgba
