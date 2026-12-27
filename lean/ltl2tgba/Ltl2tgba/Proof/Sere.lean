/-
Module: Proofs — SEREs

* `NSSat.transport`: a match depends only on the letters of its segment,
  and can be moved to any position;
* `nullable_iff`: `nullable` decides matching the empty word;
* `pd_complete`, `pd_sound`: partial derivatives are correct; for
  `r[:+]`, completeness uses `NFIter_first`, which drops the copies of `r`
  that match only the first letter, so no fixpoint is needed;
* `satB_iff`: `satB` decides satisfiability of a label;
* `isLive_some`: an answer of `isLive` is correct.
-/

import Ltl2tgba.Impl.Sere
import Ltl2tgba.Proof.Bdd

namespace Ltl2tgba

/-! ## Basic facts -/

theorem NIter.le {P : Nat → Nat → Prop} : ∀ n i j, NIter P n i j → i ≤ j
  | 0, i, j, h => by simp only [NIter] at h; omega
  | n + 1, i, j, ⟨k, h1, h2, _, _⟩ => by omega

theorem NFIter.lt {P : Nat → Nat → Prop} : ∀ n i j, NFIter P n i j → i < j
  | 0, i, j, h => by simp only [NFIter] at h; omega
  | n + 1, i, j, ⟨k, h1, h2, _, _⟩ => by omega

theorem NSSat.le (w : Nat → Nat → Bool) : ∀ r i j, NSSat w i j r → i ≤ j
  | .atom _, i, j, h => by simp only [NSSat] at h; omega
  | .eps, i, j, h => by simp only [NSSat] at h; omega
  | .or r s, i, j, h => h.elim (NSSat.le w r i j) (NSSat.le w s i j)
  | .andLM r _, i, j, h => NSSat.le w r i j h.1
  | .andNLM _ _, i, j, ⟨_, h1, h2, _⟩ => Nat.le_trans h1 h2
  | .concat _ _, i, j, ⟨_, h1, h2, _⟩ => Nat.le_trans h1 h2
  | .fusion _ _, i, j, ⟨_, h1, h2, _⟩ => by omega
  | .star _ _ _, i, j, ⟨n, _, h⟩ => NIter.le n i j h
  | .fm r, i, j, h => NSSat.le w r i j h.1
  | .fplus _, i, j, ⟨n, h⟩ => Nat.le_of_lt (NFIter.lt _ i j h)

/-- Moving and copying the letters of a segment keeps its matches. -/
theorem NSSat.transport : ∀ (r : NSere) (w w' : Nat → Nat → Bool) (i j i' : Nat),
    (∀ m, m < j - i → w' (i' + m) = w (i + m)) → NSSat w i j r →
      NSSat w' i' (i' + (j - i)) r
  | .atom b, w, w', i, j, i', hw, ⟨hj, hb⟩ => by
      subst hj
      refine ⟨by omega, ?_⟩
      have := hw 0 (by omega)
      simp only [Nat.add_zero] at this
      rw [this]; exact hb
  | .eps, _, _, i, j, i', _, h => by simp only [NSSat] at h ⊢; omega
  | .or r s, w, w', i, j, i', hw, h => h.elim
      (fun h => Or.inl (NSSat.transport r w w' i j i' hw h))
      (fun h => Or.inr (NSSat.transport s w w' i j i' hw h))
  | .andLM r s, w, w', i, j, i', hw, ⟨h1, h2⟩ =>
      ⟨NSSat.transport r w w' i j i' hw h1, NSSat.transport s w w' i j i' hw h2⟩
  | .andNLM r s, w, w', i, j, i', hw, ⟨k, hk1, hk2, h⟩ => by
      have hw' : ∀ m, m < k - i → w' (i' + m) = w (i + m) := fun m hm => hw m (by omega)
      have e : i' + (k - i) ≤ i' + (j - i) := by omega
      refine ⟨i' + (k - i), by omega, e, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨NSSat.transport r w w' i j i' hw h1, NSSat.transport s w w' i k i' hw' h2⟩
      · exact Or.inr ⟨NSSat.transport r w w' i k i' hw' h1, NSSat.transport s w w' i j i' hw h2⟩
  | .concat r s, w, w', i, j, i', hw, ⟨k, hk1, hk2, h1, h2⟩ => by
      refine ⟨i' + (k - i), by omega, by omega, ?_, ?_⟩
      · exact NSSat.transport r w w' i k i' (fun m hm => hw m (by omega)) h1
      · have := NSSat.transport s w w' k j (i' + (k - i)) (fun m hm => by
          have := hw (k - i + m) (by omega)
          rw [show i' + (k - i) + m = i' + (k - i + m) by omega,
              show k + m = i + (k - i + m) by omega]
          exact this) h2
        rwa [show i' + (k - i) + (j - k) = i' + (j - i) by omega] at this
  | .fusion r s, w, w', i, j, i', hw, ⟨k, hk1, hk2, h1, h2⟩ => by
      refine ⟨i' + (k - i), by omega, by omega, ?_, ?_⟩
      · have := NSSat.transport r w w' i (k + 1) i' (fun m hm => hw m (by omega)) h1
        rwa [show i' + (k + 1 - i) = i' + (k - i) + 1 by omega] at this
      · have := NSSat.transport s w w' k j (i' + (k - i)) (fun m hm => by
          have := hw (k - i + m) (by omega)
          rw [show i' + (k - i) + m = i' + (k - i + m) by omega,
              show k + m = i + (k - i + m) by omega]
          exact this) h2
        rwa [show i' + (k - i) + (j - k) = i' + (j - i) by omega] at this
  | .star r lo hi, w, w', i, j, i', hw, ⟨n, hn, h⟩ => by
      refine ⟨n, hn, ?_⟩
      have key : ∀ n i i', (∀ m, m < j - i → w' (i' + m) = w (i + m)) →
          NIter (fun a b => NSSat w a b r) n i j →
          NIter (fun a b => NSSat w' a b r) n i' (i' + (j - i)) := by
        intro n
        induction n with
        | zero => intro i i' _ h; simp only [NIter] at h ⊢; omega
        | succ n ih =>
            intro i i' hw ⟨k, hk1, hk2, h1, h2⟩
            refine ⟨i' + (k - i), by omega, by omega,
              NSSat.transport r w w' i k i' (fun m hm => hw m (by omega)) h1, ?_⟩
            have := ih k (i' + (k - i)) (fun m hm => by
              have := hw (k - i + m) (by omega)
              rw [show i' + (k - i) + m = i' + (k - i + m) by omega,
                  show k + m = i + (k - i + m) by omega]
              exact this) h2
            rwa [show i' + (k - i) + (j - k) = i' + (j - i) by omega] at this
      exact key n i i' hw h
  | .fm r, w, w', i, j, i', hw, ⟨h1, h2⟩ => by
      refine ⟨NSSat.transport r w w' i j i' hw h1, fun k hk1 hk2 hk => ?_⟩
      have := NSSat.transport r w' w i' k i (fun m hm => (hw m (by omega)).symm) hk
      exact h2 (i + (k - i')) (by omega) (by omega) this
  | .fplus r, w, w', i, j, i', hw, ⟨n, h⟩ => by
      refine ⟨n, ?_⟩
      have key : ∀ n i i', (∀ m, m < j - i → w' (i' + m) = w (i + m)) →
          NFIter (fun a b => NSSat w a b r) n i j →
          NFIter (fun a b => NSSat w' a b r) n i' (i' + (j - i)) := by
        intro n
        induction n with
        | zero => intro i i' _ h; simp only [NFIter] at h ⊢; omega
        | succ n ih =>
            intro i i' hw ⟨k, hk1, hk2, h1, h2⟩
            refine ⟨i' + (k - i), by omega, by omega, ?_, ?_⟩
            · have := NSSat.transport r w w' i (k + 1) i' (fun m hm => hw m (by omega)) h1
              rwa [show i' + (k + 1 - i) = i' + (k - i) + 1 by omega] at this
            · have := ih k (i' + (k - i)) (fun m hm => by
                have := hw (k - i + m) (by omega)
                rw [show i' + (k - i) + m = i' + (k - i + m) by omega,
                    show k + m = i + (k - i + m) by omega]
                exact this) h2
              rwa [show i' + (k - i) + (j - k) = i' + (j - i) by omega] at this
      exact key (n + 1) i i' hw h

/-- A match depends only on the letters of its segment. -/
theorem NSSat.congr (r : NSere) (w w' : Nat → Nat → Bool) (i j : Nat)
    (hw : ∀ m, i ≤ m → m < j → w' m = w m) (h : NSSat w i j r) : NSSat w' i j r := by
  have hle := NSSat.le w r i j h
  have := NSSat.transport r w w' i j i (fun m hm => hw (i + m) (by omega) (by omega)) h
  rwa [show i + (j - i) = j by omega] at this

/-! ## The empty word -/

theorem NIter_self {P : Nat → Nat → Prop} : ∀ n i, NIter P n i i ↔ n = 0 ∨ P i i
  | 0, i => by simp [NIter]
  | n + 1, i => by
      simp only [NIter]
      constructor
      · rintro ⟨k, h1, h2, hp, _⟩
        have : k = i := by omega
        subst this; exact Or.inr hp
      · rintro (h | hp)
        · exact absurd h (by omega)
        · refine ⟨i, Nat.le_refl _, Nat.le_refl _, hp, ?_⟩
          rcases (NIter_self n i).mpr (Or.inr hp) with h
          exact h

theorem nullable_iff (w : Nat → Nat → Bool) (i : Nat) :
    ∀ r : NSere, r.nullable = true ↔ NSSat w i i r
  | .atom _ => by simp [NSere.nullable, NSSat]
  | .eps => by simp [NSere.nullable, NSSat]
  | .or r s => by simp [NSere.nullable, NSSat, nullable_iff w i r, nullable_iff w i s]
  | .andLM r s => by simp [NSere.nullable, NSSat, nullable_iff w i r, nullable_iff w i s]
  | .andNLM r s => by
      simp only [NSere.nullable, Bool.and_eq_true, nullable_iff w i r, nullable_iff w i s, NSSat]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨i, Nat.le_refl _, Nat.le_refl _, Or.inl ⟨h1, h2⟩⟩
      · rintro ⟨k, h1, h2, h⟩
        have : k = i := by omega
        subst this
        rcases h with h | h <;> exact h
  | .concat r s => by
      simp only [NSere.nullable, Bool.and_eq_true, nullable_iff w i r, nullable_iff w i s, NSSat]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨i, Nat.le_refl _, Nat.le_refl _, h1, h2⟩
      · rintro ⟨k, h1, h2, h3, h4⟩
        have : k = i := by omega
        subst this; exact ⟨h3, h4⟩
  | .fusion _ _ => by
      simp only [NSere.nullable, Bool.false_eq_true, false_iff, NSSat]
      rintro ⟨k, h1, h2, _⟩; omega
  | .star r lo hi => by
      have hr := nullable_iff w i r
      have hall : hi.all (lo ≤ ·) = true ↔ ∀ h, hi = some h → lo ≤ h := by
        cases hi <;> simp
      simp only [NSere.nullable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hall, hr, NSSat,
        NInRange, NIter_self]
      constructor
      · rintro ⟨hhi, h | h⟩
        · exact ⟨0, ⟨by omega, fun _ _ => Nat.zero_le _⟩, Or.inl rfl⟩
        · exact ⟨lo, ⟨Nat.le_refl _, hhi⟩, Or.inr h⟩
      · rintro ⟨n, ⟨h1, h2⟩, h | h⟩
        · subst h
          exact ⟨fun h' he => by have := h2 h' he; omega, Or.inl (by omega)⟩
        · exact ⟨fun h' he => by have := h2 h' he; omega, Or.inr h⟩
  | .fm r => by
      simp only [NSere.nullable, nullable_iff w i r, NSSat]
      constructor
      · intro h; exact ⟨h, fun k h1 h2 => absurd h2 (by omega)⟩
      · exact fun h => h.1
  | .fplus _ => by
      simp only [NSere.nullable, Bool.false_eq_true, false_iff, NSSat]
      rintro ⟨n, h⟩; have := NFIter.lt _ i i h; omega

/-! ## Simplifications and unions -/

theorem NSSat_mkConcat (w : Nat → Nat → Bool) (i j : Nat) (r s : NSere) :
    NSSat w i j (NSere.mkConcat r s) ↔ NSSat w i j (.concat r s) := by
  cases r with
  | eps =>
      simp only [NSere.mkConcat, NSSat]
      constructor
      · intro h; exact ⟨i, Nat.le_refl _, NSSat.le w s i j h, rfl, h⟩
      · rintro ⟨k, _, _, rfl, h⟩; exact h
  | _ => rfl

theorem NSSat_orList (w : Nat → Nat → Bool) (i j : Nat) :
    ∀ l : List NSere, NSSat w i j (NSere.orList l) ↔ ∃ x, x ∈ l ∧ NSSat w i j x
  | [] => by simp [NSere.orList, NSSat, Bdd.eval]
  | [x] => by simp [NSere.orList]
  | x :: y :: l => by
      simp only [NSere.orList, NSSat, NSSat_orList w i j (y :: l), List.mem_cons]
      constructor
      · rintro (h | ⟨z, hz, h⟩)
        · exact ⟨x, Or.inl rfl, h⟩
        · exact ⟨z, Or.inr hz, h⟩
      · rintro ⟨z, (rfl | hz), h⟩
        · exact Or.inl h
        · exact Or.inr ⟨z, hz, h⟩

theorem mem_dedup (x : NSere) : ∀ l, x ∈ NSere.dedup l ↔ x ∈ l
  | [] => by simp [NSere.dedup]
  | y :: l => by
      unfold NSere.dedup
      split
      · rename_i h
        rw [mem_dedup x l, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | h')
          · exact h
          · exact h'
      · simp [mem_dedup x l]

theorem mem_pairs (l1 l2 : List (Bdd × NSere)) (k : NSere → NSere → NSere)
    (x : Bdd × NSere) :
    x ∈ NSere.pairs l1 l2 k ↔ ∃ a, a ∈ l1 ∧ ∃ b, b ∈ l2 ∧ a.1.and b.1 ≠ .ff ∧
      x = (a.1.and b.1, k a.2 b.2) := by
  simp only [NSere.pairs, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split at h
    · cases h
    · rename_i hne; cases h; exact ⟨a, ha, b, hb, hne, rfl⟩
  · rintro ⟨a, ha, b, hb, hne, rfl⟩
    exact ⟨a, ha, b, hb, by simp [hne]⟩

theorem ne_ff_of_eval' {b : Bdd} {v : Nat → Bool} (h : b.eval v = true) : b ≠ .ff := by
  rintro rfl; simp [Bdd.eval] at h

theorem pairs_complete {l1 l2 : List (Bdd × NSere)} {k : NSere → NSere → NSere}
    {a b : Bdd × NSere} {v : Nat → Bool} (ha : a ∈ l1) (hb : b ∈ l2)
    (hva : a.1.eval v = true) (hvb : b.1.eval v = true) :
    (a.1.and b.1, k a.2 b.2) ∈ NSere.pairs l1 l2 k :=
  (mem_pairs _ _ _ _).mpr ⟨a, ha, b, hb, ne_ff_of_eval' (v := v) (by
    rw [Bdd.eval_and, hva, hvb]; rfl), rfl⟩

/-! ## Letter classes -/

theorem mem_partitions_cons (x : Bdd × NSere) (xs : List (Bdd × NSere)) (y : Bdd × List NSere) :
    y ∈ NSere.partitions (x :: xs) ↔ ∃ l S, (l, S) ∈ NSere.partitions xs ∧
      ((y = (l.and x.1, x.2 :: S) ∧ l.and x.1 ≠ .ff) ∨
       (y = (l.and x.1.not, S) ∧ l.and x.1.not ≠ .ff)) := by
  simp only [NSere.partitions, List.mem_flatMap, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l, S⟩, hm, (rfl | rfl), hne⟩
    · exact ⟨l, S, hm, Or.inl ⟨rfl, hne⟩⟩
    · exact ⟨l, S, hm, Or.inr ⟨rfl, hne⟩⟩
  · rintro ⟨l, S, hm, (⟨rfl, hne⟩ | ⟨rfl, hne⟩)⟩
    · exact ⟨(l, S), hm, Or.inl rfl, hne⟩
    · exact ⟨(l, S), hm, Or.inr rfl, hne⟩

theorem partitions_sound (v : Nat → Bool) :
    ∀ (xs : List (Bdd × NSere)) (l : Bdd) (S : List NSere), (l, S) ∈ NSere.partitions xs →
      l.eval v = true → S = (xs.filter fun x => x.1.eval v).map Prod.snd
  | [], l, S, h, _ => by
      simp only [NSere.partitions, List.mem_singleton, Prod.mk.injEq] at h
      simp [h.2]
  | x :: xs, l, S, h, hv => by
      obtain ⟨l', S', hm, (⟨he, _⟩ | ⟨he, _⟩)⟩ := (mem_partitions_cons x xs _).mp h
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [Bdd.eval_and, Bool.and_eq_true] at hv
        rw [partitions_sound v xs l' S' hm hv.1, List.filter_cons]
        simp [hv.2]
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [Bdd.eval_and, Bdd.eval_not, Bool.and_eq_true, Bool.not_eq_true'] at hv
        rw [partitions_sound v xs l' S hm hv.1, List.filter_cons]
        simp [hv.2]

theorem partitions_complete (v : Nat → Bool) :
    ∀ xs : List (Bdd × NSere), ∃ l, l.eval v = true ∧
      (l, (xs.filter fun x => x.1.eval v).map Prod.snd) ∈ NSere.partitions xs
  | [] => ⟨.tt, rfl, by simp [NSere.partitions]⟩
  | x :: xs => by
      obtain ⟨l, hl, hm⟩ := partitions_complete v xs
      cases hx : x.1.eval v
      · have hv : (l.and x.1.not).eval v = true := by rw [Bdd.eval_and, Bdd.eval_not, hl, hx]; rfl
        refine ⟨l.and x.1.not, hv, (mem_partitions_cons x xs _).mpr ⟨l, _, hm, Or.inr ⟨?_,
          ne_ff_of_eval' hv⟩⟩⟩
        simp [hx]
      · have hv : (l.and x.1).eval v = true := by rw [Bdd.eval_and, hl, hx]; rfl
        refine ⟨l.and x.1, hv, (mem_partitions_cons x xs _).mpr ⟨l, _, hm, Or.inl ⟨?_,
          ne_ff_of_eval' hv⟩⟩⟩
        simp [hx]

/-! ## Derivatives -/

theorem NIter_first {P : Nat → Nat → Prop} :
    ∀ n i j, NIter P n i j → i < j → ∃ k n', i < k ∧ k ≤ j ∧ P i k ∧ NIter P n' k j ∧
      n' < n ∧ (n' + 1 = n ∨ P i i)
  | 0, i, j, h, hij => by simp only [NIter] at h; omega
  | n + 1, i, j, ⟨k, h1, h2, hp, hr⟩, hij => by
      by_cases hk : i < k
      · exact ⟨k, n, hk, h2, hp, hr, by omega, Or.inl rfl⟩
      · have : k = i := by omega
        subst this
        obtain ⟨k', n', a1, a2, a3, a4, a5, _⟩ := NIter_first n k j hr hij
        exact ⟨k', n', a1, a2, a3, a4, by omega, Or.inr hp⟩

theorem NIter_pad {P : Nat → Nat → Prop} (i : Nat) (hp : P i i) :
    ∀ e n j, NIter P n i j → NIter P (n + e) i j
  | 0, _, _, h => h
  | e + 1, n, j, h => by
      have := NIter_pad i hp e n j h
      rw [show n + (e + 1) = (n + e) + 1 by omega]
      exact ⟨i, Nat.le_refl _, NIter.le _ _ _ this, hp, this⟩

/-- In a fused iteration, copies matching only the first letter can be
dropped: either some copy that starts there is longer, or the whole
segment is that one letter. -/
theorem NFIter_first {P : Nat → Nat → Prop} :
    ∀ n i j, NFIter P (n + 1) i j →
      (∃ k n', i < k ∧ k < j ∧ P i (k + 1) ∧ NFIter P n' k j) ∨ (j = i + 1 ∧ P i (i + 1))
  | 0, i, j, ⟨k, h1, h2, hp, hr⟩ => by
      by_cases hk : i < k
      · exact Or.inl ⟨k, 0, hk, h2, hp, hr⟩
      · have : k = i := by omega
        subst this
        simp only [NFIter] at hr
        exact Or.inr ⟨hr, hp⟩
  | n + 1, i, j, ⟨k, h1, h2, hp, hr⟩ => by
      by_cases hk : i < k
      · exact Or.inl ⟨k, n + 1, hk, h2, hp, hr⟩
      · have : k = i := by omega
        subst this
        exact NFIter_first n k j hr

theorem mem_pd_fplus {r : NSere} {x : Bdd × NSere} (hx : x ∈ r.pd) : x ∈ (NSere.fplus r).pd := by
  simp only [NSere.pd]
  refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
  split <;> simp

theorem mem_pd_fplus_fusion {r : NSere} {x : Bdd × NSere} (hx : x ∈ r.pd) (he : x.2 ≠ .eps) :
    (x.1, .fusion x.2 (.fplus r)) ∈ (NSere.fplus r).pd := by
  simp only [NSere.pd]
  refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
  simp [he]

mutual

/-- Every non-empty match continues with some derivative. -/
theorem pd_complete (w : Nat → Nat → Bool) :
    ∀ (r : NSere) (i j : Nat), NSSat w i j r → i < j →
      ∃ x, x ∈ r.pd ∧ x.1.eval (w i) = true ∧ NSSat w (i + 1) j x.2
  | .atom b, i, j, ⟨hj, hb⟩, _ => by
      refine ⟨(b, .eps), ?_, hb, by simp only [NSSat]; omega⟩
      simp [NSere.pd, ne_ff_of_eval' hb]
  | .eps, i, j, h, hij => by simp only [NSSat] at h; omega
  | .or r s, i, j, h, hij => by
      rcases h with h | h
      · obtain ⟨x, hx, h1, h2⟩ := pd_complete w r i j h hij
        exact ⟨x, List.mem_append_left _ hx, h1, h2⟩
      · obtain ⟨x, hx, h1, h2⟩ := pd_complete w s i j h hij
        exact ⟨x, List.mem_append_right _ hx, h1, h2⟩
  | .andLM r s, i, j, ⟨h1, h2⟩, hij => by
      obtain ⟨x, hx, a1, a2⟩ := pd_complete w r i j h1 hij
      obtain ⟨y, hy, b1, b2⟩ := pd_complete w s i j h2 hij
      exact ⟨_, pairs_complete hx hy a1 b1, by rw [Bdd.eval_and, a1, b1]; rfl, ⟨a2, b2⟩⟩
  | .andNLM r s, i, j, ⟨k, hk1, hk2, h⟩, hij => by
      simp only [NSere.pd]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hk : i < k
        · obtain ⟨x, hx, a1, a2⟩ := pd_complete w r i j h1 hij
          obtain ⟨y, hy, b1, b2⟩ := pd_complete w s i k h2 hk
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (pairs_complete hx hy a1 b1)),
            by rw [Bdd.eval_and, a1, b1]; rfl, ⟨k, by omega, hk2, Or.inl ⟨a2, b2⟩⟩⟩
        · have : k = i := by omega
          subst this
          have hn : s.nullable = true := (nullable_iff w k s).mpr h2
          obtain ⟨x, hx, a1, a2⟩ := pd_complete w r k j h1 hij
          exact ⟨x, List.mem_append_left _ (List.mem_append_right _ (by simp [hn, hx])), a1, a2⟩
      · by_cases hk : i < k
        · obtain ⟨x, hx, a1, a2⟩ := pd_complete w r i k h1 hk
          obtain ⟨y, hy, b1, b2⟩ := pd_complete w s i j h2 hij
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (pairs_complete hx hy a1 b1)),
            by rw [Bdd.eval_and, a1, b1]; rfl, ⟨k, by omega, hk2, Or.inr ⟨a2, b2⟩⟩⟩
        · have : k = i := by omega
          subst this
          have hn : r.nullable = true := (nullable_iff w k r).mpr h1
          obtain ⟨y, hy, b1, b2⟩ := pd_complete w s k j h2 hij
          exact ⟨y, List.mem_append_right _ (by simp [hn, hy]), b1, b2⟩
  | .concat r s, i, j, ⟨k, hk1, hk2, h1, h2⟩, hij => by
      simp only [NSere.pd]
      by_cases hk : i < k
      · obtain ⟨x, hx, a1, a2⟩ := pd_complete w r i k h1 hk
        refine ⟨(x.1, NSere.mkConcat x.2 s), List.mem_append_left _ (List.mem_map_of_mem hx),
          a1, ?_⟩
        rw [NSSat_mkConcat]; exact ⟨k, by omega, hk2, a2, h2⟩
      · have : k = i := by omega
        subst this
        have hn : r.nullable = true := (nullable_iff w k r).mpr h1
        obtain ⟨y, hy, b1, b2⟩ := pd_complete w s k j h2 hij
        exact ⟨y, List.mem_append_right _ (by simp [hn, hy]), b1, b2⟩
  | .fusion r s, i, j, ⟨k, hk1, hk2, h1, h2⟩, hij => by
      simp only [NSere.pd]
      by_cases hk : i < k
      · obtain ⟨x, hx, a1, a2⟩ := pd_complete w r i (k + 1) h1 (by omega)
        exact ⟨(x.1, .fusion x.2 s), List.mem_append_left _ (List.mem_map_of_mem hx), a1,
          ⟨k, by omega, hk2, a2, h2⟩⟩
      · have : k = i := by omega
        subst this
        obtain ⟨x, hx, a1, a2⟩ := pd_complete w r k (k + 1) h1 (by omega)
        have hn : x.2.nullable = true := (nullable_iff w (k + 1) x.2).mpr a2
        obtain ⟨y, hy, b1, b2⟩ := pd_complete w s k j h2 hij
        have hx' : x ∈ r.pd.filter fun x => x.2.nullable := List.mem_filter.mpr ⟨hx, hn⟩
        exact ⟨_, List.mem_append_right _ (pairs_complete hx' hy a1 b1),
          by rw [Bdd.eval_and, a1, b1]; rfl, b2⟩
  | .star r lo hi, i, j, ⟨n, ⟨hlo, hhi⟩, h⟩, hij => by
      obtain ⟨k, n', hk1, hk2, hp, hrest, hn', hcase⟩ := NIter_first n i j h hij
      obtain ⟨x, hx, a1, a2⟩ := pd_complete w r i k hp hk1
      simp only [NSere.pd]
      have hguard : ¬ (hi.any (fun h => h == 0 || h < lo) = true) := by
        intro hg
        cases hi with
        | none => simp at hg
        | some h' =>
            have := hhi h' rfl
            simp only [Option.any_some, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
            omega
      simp only [hguard, Bool.false_eq_true, ite_false]
      refine ⟨_, List.mem_map_of_mem hx, a1, ?_⟩
      rw [NSSat_mkConcat]
      refine ⟨k, by omega, hk2, a2, n', ⟨?_, fun h' he => ?_⟩, hrest⟩
      · by_cases hnr : r.nullable = true
        · simp [hnr]
        · have : n' + 1 = n := by
            rcases hcase with h | h
            · exact h
            · exact absurd ((nullable_iff w i r).mpr h) hnr
          simp only [hnr, Bool.false_eq_true, ite_false]; omega
      · cases hi with
        | none => simp at he
        | some h0 =>
            simp only [Option.map_some, Option.some.injEq] at he
            have := hhi h0 rfl; omega
  | .fm r, i, j, ⟨h1, h2⟩, hij => by
      have hnn : r.nullable = false := by
        cases hnr : r.nullable
        · rfl
        · exact absurd ((nullable_iff w i r).mp hnr) (h2 i (Nat.le_refl _) hij)
      simp only [NSere.pd, hnn, Bool.false_eq_true, ite_false]
      obtain ⟨l, hl, hm⟩ := partitions_complete (w i) r.pd
      let S := (r.pd.filter fun x => x.1.eval (w i)).map Prod.snd
      obtain ⟨x, hx, a1, a2⟩ := pd_complete w r i j h1 hij
      have hxS : x.2 ∈ S := List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, a1⟩, rfl⟩
      have hS : S ≠ [] := fun h => by rw [h] at hxS; exact List.not_mem_nil hxS
      refine ⟨(l, .fm (NSere.orList (NSere.dedup S))), List.mem_filterMap.mpr ⟨(l, S), hm, ?_⟩,
        hl, ?_, ?_⟩
      · simp [hS]
      · rw [NSSat_orList]; exact ⟨x.2, (mem_dedup _ _).mpr hxS, a2⟩
      · intro k hk1 hk2 hk
        rw [NSSat_orList] at hk
        obtain ⟨y, hy, hyk⟩ := hk
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((mem_dedup _ _).mp hy)
        obtain ⟨hz1, hz2⟩ := List.mem_filter.mp hz
        exact h2 k (by omega) hk2 (pd_sound w r z i k hz1 hz2 hyk)
  | .fplus r, i, j, ⟨n, h⟩, hij => by
      rcases NFIter_first n i j h with ⟨k, n', hk, hkj, hp, hr⟩ | ⟨hj, hp⟩
      · obtain ⟨x, hx, a1, a2⟩ := pd_complete w r i (k + 1) hp (by omega)
        cases n' with
        | zero =>
            simp only [NFIter] at hr
            subst hr
            exact ⟨x, mem_pd_fplus hx, a1, a2⟩
        | succ m =>
            have he : x.2 ≠ .eps := by
              intro he
              rw [he] at a2
              simp only [NSSat] at a2
              omega
            exact ⟨_, mem_pd_fplus_fusion hx he, a1, ⟨k, by omega, hkj, a2, m, hr⟩⟩
      · subst hj
        obtain ⟨x, hx, a1, a2⟩ := pd_complete w r i (i + 1) hp (by omega)
        exact ⟨x, mem_pd_fplus hx, a1, a2⟩

/-- A derivative step gives a match. -/
theorem pd_sound (w : Nat → Nat → Bool) :
    ∀ (r : NSere) (x : Bdd × NSere) (i j : Nat), x ∈ r.pd → x.1.eval (w i) = true →
      NSSat w (i + 1) j x.2 → NSSat w i j r
  | .atom b, x, i, j, hx, hv, h => by
      simp only [NSere.pd] at hx
      split at hx
      · exact absurd hx List.not_mem_nil
      · simp only [List.mem_singleton] at hx
        subst hx
        simp only [NSSat] at h ⊢
        exact ⟨h, hv⟩
  | .eps, x, i, j, hx, _, _ => by simp [NSere.pd] at hx
  | .or r s, x, i, j, hx, hv, h => by
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl (pd_sound w r x i j hx hv h)
      · exact Or.inr (pd_sound w s x i j hx hv h)
  | .andLM r s, x, i, j, hx, hv, h => by
      obtain ⟨a, ha, b, hb, _, rfl⟩ := (mem_pairs _ _ _ _).mp hx
      rw [Bdd.eval_and, Bool.and_eq_true] at hv
      exact ⟨pd_sound w r a i j ha hv.1 h.1, pd_sound w s b i j hb hv.2 h.2⟩
  | .andNLM r s, x, i, j, hx, hv, h => by
      simp only [NSere.pd, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · obtain ⟨a, ha, b, hb, _, rfl⟩ := (mem_pairs _ _ _ _).mp hx
        rw [Bdd.eval_and, Bool.and_eq_true] at hv
        obtain ⟨k, hk1, hk2, h⟩ := h
        refine ⟨k, by omega, hk2, ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨pd_sound w r a i j ha hv.1 h1, pd_sound w s b i k hb hv.2 h2⟩
        · exact Or.inr ⟨pd_sound w r a i k ha hv.1 h1, pd_sound w s b i j hb hv.2 h2⟩
      · split at hx
        · rename_i hn
          exact ⟨i, Nat.le_refl _, NSSat.le w _ _ _ (pd_sound w r x i j hx hv h),
            Or.inl ⟨pd_sound w r x i j hx hv h, (nullable_iff w i s).mp hn⟩⟩
        · exact absurd hx List.not_mem_nil
      · split at hx
        · rename_i hn
          exact ⟨i, Nat.le_refl _, NSSat.le w _ _ _ (pd_sound w s x i j hx hv h),
            Or.inr ⟨(nullable_iff w i r).mp hn, pd_sound w s x i j hx hv h⟩⟩
        · exact absurd hx List.not_mem_nil
  | .concat r s, x, i, j, hx, hv, h => by
      simp only [NSere.pd, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩ | hx
      · rw [NSSat_mkConcat] at h
        obtain ⟨k, hk1, hk2, h1, h2⟩ := h
        exact ⟨k, by omega, hk2, pd_sound w r a i k ha hv h1, h2⟩
      · split at hx
        · rename_i hn
          have := pd_sound w s x i j hx hv h
          exact ⟨i, Nat.le_refl _, NSSat.le w _ _ _ this, (nullable_iff w i r).mp hn, this⟩
        · exact absurd hx List.not_mem_nil
  | .fusion r s, x, i, j, hx, hv, h => by
      simp only [NSere.pd, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩ | hx
      · obtain ⟨k, hk1, hk2, h1, h2⟩ := h
        exact ⟨k, by omega, hk2, pd_sound w r a i (k + 1) ha hv h1, h2⟩
      · obtain ⟨a, ha, b, hb, _, rfl⟩ := (mem_pairs _ _ _ _).mp hx
        obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
        rw [Bdd.eval_and, Bool.and_eq_true] at hv
        have hs := pd_sound w s b i j hb hv.2 h
        refine ⟨i, Nat.le_refl _, by have := NSSat.le w _ _ _ h; omega, ?_, hs⟩
        exact pd_sound w r a i (i + 1) ha1 hv.1 ((nullable_iff w (i + 1) a.2).mp ha2)
  | .star r lo hi, x, i, j, hx, hv, h => by
      simp only [NSere.pd] at hx
      split at hx
      · exact absurd hx List.not_mem_nil
      · rename_i hguard
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        rw [NSSat_mkConcat] at h
        obtain ⟨k, hk1, hk2, h1, n', ⟨hlo', hhi'⟩, hrest⟩ := h
        have hr := pd_sound w r a i k ha hv h1
        have hiter : NIter (fun a b => NSSat w a b r) (n' + 1) i j :=
          ⟨k, by omega, hk2, hr, hrest⟩
        have hhi_ok : ∀ h0, hi = some h0 → 0 < h0 ∧ lo ≤ h0 := by
          intro h0 he
          subst he
          simp only [Option.any_some, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hguard
          omega
        by_cases hnr : r.nullable = true
        · refine ⟨n' + 1 + (lo - (n' + 1)), ⟨by omega, fun h0 he => ?_⟩,
            NIter_pad i ((nullable_iff w i r).mp hnr) _ _ _ hiter⟩
          have := hhi' (h0 - 1) (by rw [he]; rfl)
          have := hhi_ok h0 he
          omega
        · simp only [hnr, Bool.false_eq_true, ite_false] at hlo'
          refine ⟨n' + 1, ⟨by omega, fun h0 he => ?_⟩, hiter⟩
          have := hhi' (h0 - 1) (by rw [he]; rfl)
          have := hhi_ok h0 he
          omega
  | .fm r, x, i, j, hx, hv, h => by
      simp only [NSere.pd] at hx
      split at hx
      · exact absurd hx List.not_mem_nil
      · rename_i hnn
        obtain ⟨⟨l, S⟩, hm, he⟩ := List.mem_filterMap.mp hx
        split at he
        · cases he
        · cases he
          have hS := partitions_sound (w i) r.pd l S hm hv
          obtain ⟨h1, h2⟩ := h
          rw [NSSat_orList] at h1
          obtain ⟨y, hy, hyj⟩ := h1
          rw [hS] at hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((mem_dedup _ _).mp hy)
          obtain ⟨hz1, hz2⟩ := List.mem_filter.mp hz
          refine ⟨pd_sound w r z i j hz1 hz2 hyj, fun k hk1 hk2 hk => ?_⟩
          by_cases hki : k = i
          · subst hki
            exact hnn ((nullable_iff w k r).mpr hk)
          · obtain ⟨u, hu, u1, u2⟩ := pd_complete w r i k hk (by omega)
            refine h2 k (by omega) hk2 ?_
            rw [NSSat_orList]
            refine ⟨u.2, (mem_dedup _ _).mpr ?_, u2⟩
            rw [hS]
            exact List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, u1⟩, rfl⟩
  | .fplus r, x, i, j, hx, hv, h => by
      simp only [NSere.pd] at hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
      have last : x = y → NSSat w i j (.fplus r) := by
        rintro rfl
        have hr := pd_sound w r x i j hy hv h
        have hle := NSSat.le w _ _ _ h
        refine ⟨0, j - 1, by omega, by omega, ?_, ?_⟩
        · rwa [show j - 1 + 1 = j by omega]
        · simp only [NFIter]; omega
      split at hxy
      · exact last (List.mem_singleton.mp hxy)
      · rcases List.mem_cons.mp hxy with hxy | hxy
        · exact last hxy
        · have hxy := List.mem_singleton.mp hxy
          subst hxy
          obtain ⟨k, hk1, hk2, h1, n, h2⟩ := h
          exact ⟨n + 1, k, by omega, hk2, pd_sound w r y i (k + 1) hy hv h1, h2⟩

end

/-! ## Satisfiable labels -/

/-- The valuation a cube describes. -/
def cubeVal (c : List (Nat × Bool)) (p : Nat) : Bool :=
  match c.find? (fun x => x.1 == p) with
  | some x => x.2
  | none => false

theorem satB_iff (b : Bdd) : NSere.satB b = true ↔ ∃ v, b.eval v = true := by
  constructor
  · intro h
    obtain ⟨c, hc, hcons⟩ := List.any_eq_true.mp h
    refine ⟨cubeVal c, (Bdd.eval_iff_cubes _ b).mpr ⟨c, hc, fun x hx => ?_⟩⟩
    unfold cubeVal
    cases hf : c.find? (fun y => y.1 == x.1) with
    | none =>
        have := List.find?_eq_none.mp hf x hx
        simp at this
    | some y =>
        have hy := List.mem_of_find?_eq_some hf
        have hyx : y.1 = x.1 := by simpa using List.find?_some hf
        unfold NSere.consistent at hcons
        have := List.all_eq_true.mp (List.all_eq_true.mp hcons y hy) x hx
        simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at this
        rcases this with h | h
        · exact absurd hyx h
        · exact h
  · rintro ⟨v, hv⟩
    obtain ⟨c, hc, hall⟩ := (Bdd.eval_iff_cubes v b).mp hv
    refine List.any_eq_true.mpr ⟨c, hc, ?_⟩
    unfold NSere.consistent
    refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun y hy => ?_
    have h1 := hall x hx
    have h2 := hall y hy
    by_cases hxy : x.1 = y.1
    · simp only [hxy, bne_self_eq_false, Bool.false_or, beq_iff_eq]
      rw [← h1, ← h2, hxy]
    · simp [hxy]

/-! ## Liveness -/

/-- Some finite word matches `r`. -/
def Live (r : NSere) : Prop := ∃ w i j, NSSat w i j r

theorem live_of_pd {r : NSere} {x : Bdd × NSere} (hx : x ∈ r.pd) (hs : NSere.satB x.1 = true)
    (hl : Live x.2) : Live r := by
  obtain ⟨v, hv⟩ := (satB_iff x.1).mp hs
  obtain ⟨w, i, j, h⟩ := hl
  -- move the match to start at 1 and put the letter `v` at 0
  have hle := NSSat.le w _ _ _ h
  let w' : Nat → Nat → Bool := fun m => if m = 0 then v else w (i + (m - 1))
  have h' : NSSat w' 1 (1 + (j - i)) x.2 :=
    NSSat.transport x.2 w w' i j 1 (fun m _ => by
      simp only [w', show 1 + m ≠ 0 by omega, ite_false]
      congr 1; omega) h
  exact ⟨w', 0, 1 + (j - i), pd_sound w' r x 0 _ hx (by simp [w', hv]) h'⟩

theorem not_live_of_closed (S : List NSere)
    (hclosed : ∀ x, x ∈ S → x.nullable = false ∧
      ∀ y, y ∈ x.pd → NSere.satB y.1 = true → y.2 ∈ S) :
    ∀ x, x ∈ S → ¬ Live x := by
  -- by induction on the length of a match
  have key : ∀ d w i j x, j = i + d → x ∈ S → ¬ NSSat w i j x := by
    intro d
    induction d with
    | zero =>
        intro w i j x hj hx h
        have := (nullable_iff w i x).mpr (by rw [hj, Nat.add_zero] at h; exact h)
        rw [(hclosed x hx).1] at this; cases this
    | succ d ih =>
        intro w i j x hj hx h
        obtain ⟨y, hy, hv, hrest⟩ := pd_complete w x i j h (by omega)
        have hs : NSere.satB y.1 = true := (satB_iff y.1).mpr ⟨_, hv⟩
        exact ih w (i + 1) j y.2 (by omega) ((hclosed x hx).2 y hy hs) hrest
  intro x hx ⟨w, i, j, h⟩
  exact key (j - i) w i j x (by have := NSSat.le w _ _ _ h; omega) hx h

/-- The search invariant: every seen SERE is live only if a seen SERE
reaches the start, and every seen SERE not waiting is processed. -/
theorem liveSearch_spec (r0 : NSere) :
    ∀ (fuel : Nat) (todo seen : List NSere) (b : Bool),
      (∀ x, x ∈ seen → Live x → Live r0) → (∀ x, x ∈ todo → x ∈ seen) →
      (∀ x, x ∈ seen → x ∉ todo → x.nullable = false ∧
        ∀ y, y ∈ x.pd → NSere.satB y.1 = true → y.2 ∈ seen) →
      r0 ∈ seen →
      NSere.liveSearch fuel todo seen = some b → (b = true ↔ Live r0)
  | 0, _, _, _, _, _, _, _, h => by simp [NSere.liveSearch] at h
  | _ + 1, [], seen, b, hreach, _, hproc, hr0, h => by
      simp only [NSere.liveSearch, Option.some.injEq] at h
      subst h
      simp only [Bool.false_eq_true, false_iff]
      exact not_live_of_closed seen (fun x hx => hproc x hx List.not_mem_nil) r0 hr0
  | fuel + 1, r :: todo, seen, b, hreach, htodo, hproc, hr0, h => by
      unfold NSere.liveSearch at h
      split at h
      · rename_i hn
        simp only [Option.some.injEq] at h
        subst h
        simp only [true_iff]
        exact hreach r (htodo r (List.mem_cons_self ..))
          ⟨fun _ _ => false, 0, 0, (nullable_iff _ 0 r).mp hn⟩
      · rename_i hn
        simp only [Bool.not_eq_true] at hn
        refine liveSearch_spec r0 fuel _ _ b ?_ ?_ ?_ (List.mem_append_left _ hr0) h
        · intro x hx hl
          rcases List.mem_append.mp hx with hx | hx
          · exact hreach x hx hl
          · rw [mem_dedup] at hx
            obtain ⟨hx, _⟩ := List.mem_filter.mp hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
            exact hreach r (htodo r (List.mem_cons_self ..)) (live_of_pd hy1 hy2 hl)
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ (htodo x (List.mem_cons_of_mem _ hx))
          · exact List.mem_append_right _ hx
        · intro x hx hnt
          have hnt1 : x ∉ todo := fun h => hnt (List.mem_append_left _ h)
          have hnt2 : x ∉ NSere.dedup ((r.pd.filter fun x => NSere.satB x.1).map Prod.snd |>.filter
              fun x => !(seen.contains x)) := fun h => hnt (List.mem_append_right _ h)
          rcases List.mem_append.mp hx with hx | hx
          · by_cases hxr : x = r
            · subst hxr
              refine ⟨hn, fun y hy hs => ?_⟩
              by_cases hys : y.2 ∈ seen
              · exact List.mem_append_left _ hys
              · refine List.mem_append_right _ ((mem_dedup _ _).mpr (List.mem_filter.mpr
                  ⟨List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, hs⟩, rfl⟩, ?_⟩))
                simpa [List.contains_iff_mem] using hys
            · obtain ⟨p1, p2⟩ := hproc x hx (fun h => by
                rcases List.mem_cons.mp h with h | h
                · exact hxr h
                · exact hnt1 h)
              exact ⟨p1, fun y hy hs => List.mem_append_left _ (p2 y hy hs)⟩
          · exact absurd hx hnt2

theorem isLive_some (r : NSere) (b : Bool) (h : r.isLive = some b) : (b = true ↔ Live r) :=
  liveSearch_spec r _ [r] [r] b (fun x hx hl => by
      simp only [List.mem_singleton] at hx; subst hx; exact hl)
    (fun x hx => hx)
    (fun x hx hnt => absurd hx (by simpa using hnt))
    (List.mem_singleton.mpr rfl) h

end Ltl2tgba
