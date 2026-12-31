/-
Module: Proofs — the order on the paths of Safra trees

`PSafra.better` (`Impl/PSafra.lean`) is a strict total order on lists of
naturals: the lexicographic order in which a list comes before its own
prefixes.  This module proves that, and the facts on sequences of paths
that the completeness proof of the determinization needs:

* `stab`: a sequence of lists of bounded length that never gets worse
  (no element is better than its successor) is eventually constant;
* `pre b`: a path up to its first brace `≥ b`; it is monotone, and the
  steps of the construction never make it worse (`pre_cut`, `pre_map`).
-/

import Ltl2tgba.Impl.PSafra

namespace Ltl2tgba
namespace PSafra

/-! ## `better` is a strict total order -/

@[simp] theorem better_nil (l : List Nat) : better [] l = false := by
  cases l <;> rfl

@[simp] theorem better_cons_nil (a : Nat) (l : List Nat) : better (a :: l) [] = true := rfl

theorem better_cons_cons (a b : Nat) (as bs : List Nat) :
    better (a :: as) (b :: bs) = true ↔ a < b ∨ (a = b ∧ better as bs = true) := by
  simp [better]

theorem better_irrefl : ∀ l : List Nat, better l l = false
  | [] => rfl
  | a :: as => by
      have := better_irrefl as
      simp [better, this]

theorem better_trans : ∀ (a b c : List Nat), better a b = true → better b c = true →
    better a c = true
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      rw [better_cons_cons] at h1 h2 ⊢
      rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inl h1
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, better_trans xs ys zs h1 h2⟩

theorem better_total : ∀ (a b : List Nat), better a b = false → better b a = false → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h1, h2 => by
      have h1' : ¬ (x < y ∨ (x = y ∧ better xs ys = true)) := by
        rw [← better_cons_cons]; simp [h1]
      have h2' : ¬ (y < x ∨ (y = x ∧ better ys xs = true)) := by
        rw [← better_cons_cons]; simp [h2]
      have hxy : x = y := by omega
      subst hxy
      have e1 : better xs ys = false := by simpa using h1'
      have e2 : better ys xs = false := by simpa using h2'
      rw [better_total xs ys e1 e2]

theorem better_asymm (a b : List Nat) (h : better a b = true) : better b a = false := by
  cases h' : better b a
  · rfl
  · have := better_trans a b a h h'
    rw [better_irrefl] at this
    cases this

/-- A list is better than its proper prefixes. -/
theorem better_append : ∀ (l r : List Nat), r ≠ [] → better (l ++ r) l = true
  | [], r, h => by
      cases r with
      | nil => exact absurd rfl h
      | cons _ _ => rfl
  | a :: as, r, h => by
      show better (a :: (as ++ r)) (a :: as) = true
      rw [better_cons_cons]
      exact Or.inr ⟨rfl, better_append as r h⟩

/-- `x` is not worse than `y` and `y` not worse than `z`. -/
theorem notWorse_trans (x y z : List Nat) (h1 : better y x = false) (h2 : better z y = false) :
    better z x = false := by
  cases h : better z x
  · rfl
  · exfalso
    cases h3 : better y z
    · have := better_total y z h3 h2
      subst this
      rw [h] at h1; cases h1
    · have := better_trans y z x h3 h
      rw [this] at h1; cases h1

theorem notWorse_of_better (x y : List Nat) (h : better x y = true) : better y x = false :=
  better_asymm x y h

/-! ## Stabilization -/

/-- A non-increasing sequence of naturals is eventually constant. -/
theorem nat_stab (f : Nat → Nat) (t0 : Nat) (h : ∀ t, t0 ≤ t → f (t + 1) ≤ f t) :
    ∃ t1, t0 ≤ t1 ∧ ∀ t, t1 ≤ t → f t = f t1 := by
  -- induction on the value at `t0`
  suffices key : ∀ n t0, f t0 ≤ n → (∀ t, t0 ≤ t → f (t + 1) ≤ f t) →
      ∃ t1, t0 ≤ t1 ∧ ∀ t, t1 ≤ t → f t = f t1 from key (f t0) t0 (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
      intro t0 h0 hs
      refine ⟨t0, Nat.le_refl _, fun t ht => ?_⟩
      have : ∀ k, f (t0 + k) = 0 := by
        intro k
        induction k with
        | zero => simpa using h0
        | succ k ih =>
            have := hs (t0 + k) (by omega)
            rw [← Nat.add_assoc]; omega
      have e1 := this (t - t0)
      rw [Nat.add_sub_cancel' ht] at e1
      rw [e1]; have := this 0; simpa using this.symm
  | succ n ih =>
      intro t0 h0 hs
      by_cases hc : ∀ t, t0 ≤ t → f t = f t0
      · exact ⟨t0, Nat.le_refl _, hc⟩
      · simp only [Classical.not_forall] at hc
        obtain ⟨t, ht, hne⟩ := hc
        have hle : ∀ k, f (t0 + k) ≤ f t0 := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk => have := hs (t0 + k) (by omega); rw [← Nat.add_assoc]; omega
        have hlt : f t < f t0 := by
          have := hle (t - t0)
          rw [Nat.add_sub_cancel' ht] at this
          omega
        obtain ⟨t1, h1, h2⟩ := ih t (by omega) (fun s hs' => hs s (by omega))
        exact ⟨t1, by omega, h2⟩

/-- A sequence of lists of length at most `L` that never gets worse from
`t0` on is eventually constant. -/
theorem stab : ∀ (L : Nat) (s : Nat → List Nat) (t0 : Nat), (∀ t, (s t).length ≤ L) →
    (∀ t, t0 ≤ t → better (s t) (s (t + 1)) = false) →
    ∃ t1, t0 ≤ t1 ∧ ∀ t, t1 ≤ t → s t = s t1
  | 0, s, t0, hl, _ => by
      refine ⟨t0, Nat.le_refl _, fun t _ => ?_⟩
      have a := hl t; have b := hl t0
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp a),
        List.length_eq_zero_iff.mp (Nat.le_zero.mp b)]
  | L + 1, s, t0, hl, hs => by
      by_cases hc : ∃ t, t0 ≤ t ∧ s t ≠ []
      · obtain ⟨t', ht', hne⟩ := hc
        -- nonempty from `t'` on
        have hnn : ∀ k, s (t' + k) ≠ [] := by
          intro k
          induction k with
          | zero => simpa using hne
          | succ k ih =>
              intro h0
              have := hs (t' + k) (by omega)
              have h0' : s (t' + k + 1) = [] := h0
              rw [h0'] at this
              cases hk : s (t' + k) with
              | nil => exact ih hk
              | cons _ _ => rw [hk] at this; simp at this
        have hcons : ∀ t, t' ≤ t → ∃ a l, s t = a :: l := by
          intro t ht
          have := hnn (t - t')
          rw [Nat.add_sub_cancel' ht] at this
          cases h : s t with
          | nil => exact absurd h this
          | cons a l => exact ⟨a, l, rfl⟩
        let hd : Nat → Nat := fun t => (s t).headD 0
        let tl : Nat → List Nat := fun t => (s t).tail
        have hstep : ∀ t, t' ≤ t → hd (t + 1) ≤ hd t ∧
            (hd (t + 1) = hd t → better (tl t) (tl (t + 1)) = false) := by
          intro t ht
          obtain ⟨a, l, ha⟩ := hcons t ht
          obtain ⟨c, m, hc⟩ := hcons (t + 1) (by omega)
          have := hs t (by omega)
          rw [ha, hc] at this
          have hn : ¬ (a < c ∨ (a = c ∧ better l m = true)) := by
            rw [← better_cons_cons]; simp [this]
          simp only [hd, tl, ha, hc, List.headD_cons, List.tail_cons]
          refine ⟨by omega, fun he => ?_⟩
          subst he
          simpa using hn
        obtain ⟨t2, h2a, h2b⟩ := nat_stab hd t' (fun t ht => (hstep t ht).1)
        obtain ⟨t3, h3a, h3b⟩ := stab L tl t2
          (fun t => by
            have := hl t
            simp only [tl, List.length_tail]; omega)
          (fun t ht => (hstep t (by omega)).2 (by rw [h2b t ht, h2b (t + 1) (by omega)]))
        refine ⟨t3, by omega, fun t ht => ?_⟩
        obtain ⟨a, l, ha⟩ := hcons t (by omega)
        obtain ⟨c, m, hc⟩ := hcons t3 (by omega)
        have e1 : hd t = hd t3 := by rw [h2b t (by omega), h2b t3 (by omega)]
        have e2 := h3b t ht
        simp only [hd, tl, ha, hc, List.headD_cons, List.tail_cons] at e1 e2
        rw [ha, hc, e1, e2]
      · simp only [not_exists, not_and, Classical.not_not] at hc
        exact ⟨t0, Nat.le_refl _, fun t ht => by rw [hc t ht, hc t0 (Nat.le_refl _)]⟩

/-- A sequence of lists of bounded length that never gets worse from `t0`
on cannot get better infinitely often. -/
theorem stab_contra (L : Nat) (s : Nat → List Nat) (t0 : Nat) (hl : ∀ t, (s t).length ≤ L)
    (hs : ∀ t, t0 ≤ t → better (s t) (s (t + 1)) = false)
    (hinf : ∀ n, ∃ t, n ≤ t ∧ better (s (t + 1)) (s t) = true) : False := by
  obtain ⟨t1, h1, h2⟩ := stab L s t0 hl hs
  obtain ⟨t, ht, hb⟩ := hinf t1
  rw [h2 t ht, h2 (t + 1) (by omega), better_irrefl] at hb
  cases hb

/-! ## A path up to its first brace `≥ b` -/

/-- The path up to and including its first brace `≥ b`. -/
def pre (b : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x < b then x :: pre b xs else [x]

theorem pre_length (b : Nat) : ∀ l : List Nat, (pre b l).length ≤ l.length
  | [] => Nat.le_refl _
  | x :: xs => by
      unfold pre
      split
      · simp only [List.length_cons]; have := pre_length b xs; omega
      · simp

/-- `pre` is monotone. -/
theorem pre_mono (b : Nat) : ∀ (x y : List Nat), better x y = false →
    better (pre b x) (pre b y) = false
  | [], _, _ => by simp [pre]
  | _ :: _, [], h => by simp at h
  | a :: as, c :: cs, h => by
      have hn : ¬ (a < c ∨ (a = c ∧ better as cs = true)) := by
        rw [← better_cons_cons]; simp [h]
      simp only [pre]
      by_cases hac : a = c
      · subst hac
        have h' : better as cs = false := by simpa using hn
        by_cases hb : a < b
        · simp only [hb, ite_true]
          have := pre_mono b as cs h'
          simp [better, this]
        · simp only [hb, ite_false]
          exact better_irrefl _
      · have hgt : c < a := by omega
        split <;> split <;> simp [better] <;> omega

theorem pre_of_lt (b : Nat) : ∀ l : List Nat, (∀ x, x ∈ l → x < b) → pre b l = l
  | [], _ => rfl
  | x :: xs, h => by
      simp only [pre, h x List.mem_cons_self, ite_true,
        pre_of_lt b xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem pre_append_of_ge (b n : Nat) : ∀ l : List Nat, (∃ x, x ∈ l ∧ b ≤ x) →
    pre b (l ++ [n]) = pre b l
  | [], ⟨_, hx, _⟩ => by simp at hx
  | x :: xs, ⟨y, hy, hby⟩ => by
      show pre b (x :: (xs ++ [n])) = pre b (x :: xs)
      simp only [pre]
      split
      · rename_i hx
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · rw [pre_append_of_ge b n xs ⟨y, hy, hby⟩]
      · rfl

theorem exists_ge_pre (b : Nat) : ∀ l : List Nat,
    (∃ x, x ∈ pre b l ∧ b ≤ x) ↔ (∃ x, x ∈ l ∧ b ≤ x)
  | [] => by simp [pre]
  | x :: xs => by
      have ih := exists_ge_pre b xs
      simp only [pre]
      split
      · rename_i hx
        constructor
        · rintro ⟨y, hy, hby⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · obtain ⟨z, hz, hbz⟩ := ih.mp ⟨y, hy, hby⟩
            exact ⟨z, List.mem_cons_of_mem _ hz, hbz⟩
        · rintro ⟨y, hy, hby⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · obtain ⟨z, hz, hbz⟩ := ih.mpr ⟨y, hy, hby⟩
            exact ⟨z, List.mem_cons_of_mem _ hz, hbz⟩
      · rename_i hx
        exact ⟨fun _ => ⟨x, List.mem_cons_self, by omega⟩,
          fun _ => ⟨x, List.mem_singleton_self _, by omega⟩⟩

/-- Cutting after a brace `≥ b` keeps `pre b`. -/
theorem pre_cut (b : Nat) (g : Nat → Bool) : ∀ l : List Nat, (∀ x, x ∈ l → g x = true → b ≤ x) →
    pre b (cut g l) = pre b l
  | [], _ => rfl
  | x :: xs, h => by
      simp only [cut]
      split
      · rename_i hg
        have := h x List.mem_cons_self hg
        simp [pre, show ¬ x < b by omega]
      · simp only [pre]
        split
        · rw [pre_cut b g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
        · rfl

/-- A renaming that keeps the braces below `b`, keeps the others `≥ b`
and does not increase them does not make `pre b` worse; it makes it
better when it decreases every brace `≥ b` and there is one. -/
theorem pre_map (b : Nat) (f : Nat → Nat) : ∀ l : List Nat,
    (∀ x, x ∈ l → x < b → f x = x) → (∀ x, x ∈ l → b ≤ x → b ≤ f x ∧ f x ≤ x) →
    better (pre b l) (pre b (l.map f)) = false ∧
      ((∀ x, x ∈ l → b ≤ x → f x < x) → (∃ x, x ∈ l ∧ b ≤ x) →
        better (pre b (l.map f)) (pre b l) = true)
  | [], _, _ => ⟨by simp [pre], fun _ ⟨_, hx, _⟩ => by simp at hx⟩
  | x :: xs, h1, h2 => by
      have ih := pre_map b f xs (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
        (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, pre]
      by_cases hx : x < b
      · have hf : f x = x := h1 x List.mem_cons_self hx
        simp only [hx, hf, ite_true]
        refine ⟨?_, fun hs ⟨y, hy, hby⟩ => ?_⟩
        · simp [better, ih.1]
        · rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := ih.2 (fun z hz hbz => hs z (List.mem_cons_of_mem _ hz) hbz) ⟨y, hy, hby⟩
            simp [better, this]
      · obtain ⟨hf1, hf2⟩ := h2 x List.mem_cons_self (by omega)
        simp only [hx, show ¬ f x < b by omega, ite_false]
        refine ⟨?_, fun hs _ => ?_⟩
        · simp [better]; omega
        · have := hs x List.mem_cons_self (by omega)
          simp [better]; omega

end PSafra
end Ltl2tgba
