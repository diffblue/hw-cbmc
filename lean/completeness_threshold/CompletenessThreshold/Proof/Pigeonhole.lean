/-
Module: Proof — pigeonhole principle and cartesian products of lists
-/

import CompletenessThreshold.Impl.SccBound

namespace CompletenessThreshold

/-- If `f 0, ..., f (m-1)` are pairwise different and all in `L`, then
`m ≤ L.length`. -/
theorem pigeonhole {α : Type} [DecidableEq α] (f : Nat → α) :
    ∀ (m : Nat) (L : List α), (∀ i, i < m → f i ∈ L) →
      (∀ i j, i < j → j < m → f i ≠ f j) → m ≤ L.length
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, L, hmem, hne => by
    have hm : f m ∈ L := hmem m (Nat.lt_succ_self m)
    have ih := pigeonhole f m (L.erase (f m))
      (fun i hi => (List.mem_erase_of_ne (hne i m hi (Nat.lt_succ_self m))).2
        (hmem i (Nat.lt_succ_of_lt hi)))
      (fun i j hij hj => hne i j hij (Nat.lt_succ_of_lt hj))
    rw [List.length_erase_of_mem hm] at ih
    have : 0 < L.length := List.length_pos_of_mem hm
    omega

variable {β : Type}

/-- the cartesian product of a list of lists -/
def cart : List (List β) → List (List β)
  | [] => [[]]
  | L :: Ls => L.flatMap (fun b => (cart Ls).map (b :: ·))

theorem sum_map_const {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ L ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem length_cart : ∀ Ls : List (List β),
    (cart Ls).length = product (Ls.map List.length)
  | [] => rfl
  | L :: Ls => by
    simp only [cart, List.length_flatMap, List.length_map, List.map_cons, product]
    rw [length_cart Ls, sum_map_const]

theorem mem_cart (f : Nat → β) (L : Nat → List β) : ∀ is : List Nat,
    (∀ i, i ∈ is → f i ∈ L i) → is.map f ∈ cart (is.map L)
  | [], _ => by simp [cart]
  | i :: is, h => by
    simp only [List.map_cons, cart]
    rw [List.mem_flatMap]
    exact ⟨f i, h i (by simp), List.mem_map.2
      ⟨is.map f, mem_cart f L is (fun j hj => h j (by simp [hj])), rfl⟩⟩

theorem map_eq_map {α : Type} {f g : Nat → α} : ∀ is : List Nat,
    is.map f = is.map g → ∀ i, i ∈ is → f i = g i
  | [], _, _, hi => by simp at hi
  | j :: is, h, i, hi => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hi with rfl | hi
    · exact h.1
    · exact map_eq_map is h.2 i hi

end CompletenessThreshold
