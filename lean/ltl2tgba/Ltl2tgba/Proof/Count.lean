/-
Module: Proofs — counting lists without duplicates

General facts used by the termination bounds (`Proof/SereFinite.lean`,
`Proof/TableauFinite.lean`): `arrangements n xs` lists every list without
duplicates whose elements are taken from `xs` (`mem_arrangements`), and
has `arrCount n` entries when `xs` has `n` elements
(`length_arrangements`), where `arrCount n = Σ_{k ≤ n} n! / (n - k)!`;
`subLists l` lists the `2 ^ l.length` sublists of `l`.
Nothing here models code of the translator.
-/

namespace Ltl2tgba

/-- The lists without duplicates over the elements of `xs`, for `xs` of
length `n` (the empty list, and each element of `xs` followed by such a
list over the others).  Duplicates in `xs` give repeated entries. -/
def arrangements {α : Type} [DecidableEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n + 1, xs => [] :: xs.flatMap fun x => (arrangements n (xs.erase x)).map (x :: ·)

/-- The lists without duplicates over the elements of `xs`. -/
def nodupLists {α : Type} [DecidableEq α] (xs : List α) : List (List α) :=
  arrangements xs.length xs

/-- The number of lists without duplicates over `n` distinct elements:
`arrCount (n + 1) = 1 + (n + 1) * arrCount n`. -/
def arrCount : Nat → Nat
  | 0 => 1
  | n + 1 => 1 + (n + 1) * arrCount n

/-- A sum of a constant function. -/
theorem sum_map_const {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (l : List α), (∀ x, x ∈ l → f x = c) → (l.map f).sum = l.length * c
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [h x (List.mem_cons_self ..), sum_map_const f c xs fun y hy =>
        h y (List.mem_cons_of_mem _ hy), Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The length of a `flatMap` whose pieces all have length `c`. -/
theorem length_flatMap_const {α β : Type} (f : α → List β) (c : Nat) (l : List α)
    (h : ∀ x, x ∈ l → (f x).length = c) : (l.flatMap f).length = l.length * c := by
  rw [List.length_flatMap]
  exact sum_map_const (fun x => (f x).length) c l h

theorem length_arrangements {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (xs : List α), xs.length = n → (arrangements n xs).length = arrCount n
  | 0, _, _ => rfl
  | n + 1, xs, hn => by
      simp only [arrangements, List.length_cons, arrCount]
      rw [length_flatMap_const _ (arrCount n) xs fun x hx => by
        rw [List.length_map, length_arrangements n (xs.erase x)
          (by rw [List.length_erase_of_mem hx, hn]; rfl)], hn]
      omega

theorem length_nodupLists {α : Type} [DecidableEq α] (xs : List α) :
    (nodupLists xs).length = arrCount xs.length :=
  length_arrangements _ xs rfl

theorem mem_arrangements {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (xs L : List α), xs.length = n → L.Nodup → (∀ y, y ∈ L → y ∈ xs) →
      L ∈ arrangements n xs
  | 0, xs, L, hn, _, hsub => by
      have hx : xs = [] := List.eq_nil_of_length_eq_zero hn
      subst hx
      cases L with
      | nil => exact List.mem_singleton.mpr rfl
      | cons y _ => exact absurd (hsub y (List.mem_cons_self ..)) List.not_mem_nil
  | n + 1, xs, L, hn, hnd, hsub => by
      cases L with
      | nil => exact List.mem_cons_self ..
      | cons y L' =>
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y, hsub y (List.mem_cons_self ..),
            List.mem_map.mpr ⟨L', ?_, rfl⟩⟩)
          have hy := hsub y (List.mem_cons_self ..)
          obtain ⟨hyL, hnd'⟩ := List.nodup_cons.mp hnd
          refine mem_arrangements n _ L' (by rw [List.length_erase_of_mem hy, hn]; rfl) hnd'
            fun z hz => ?_
          have hzy : z ≠ y := fun h => hyL (h ▸ hz)
          exact (List.mem_erase_of_ne hzy).mpr (hsub z (List.mem_cons_of_mem _ hz))

/-- Every list without duplicates over the elements of `xs` is listed. -/
theorem mem_nodupLists {α : Type} [DecidableEq α] (xs L : List α) (hnd : L.Nodup)
    (hsub : ∀ y, y ∈ L → y ∈ xs) : L ∈ nodupLists xs :=
  mem_arrangements _ xs L rfl hnd hsub

/-! ## Sublists -/

/-- All sublists of a list (in no particular order). -/
def subLists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (subLists xs).map (x :: ·) ++ subLists xs

theorem length_subLists {α : Type} : ∀ l : List α, (subLists l).length = 2 ^ l.length
  | [] => rfl
  | _ :: xs => by
      simp only [subLists, List.length_append, List.length_map, length_subLists xs,
        List.length_cons, Nat.pow_succ]
      omega

theorem mem_subLists {α : Type} {l s : List α} (h : s.Sublist l) : s ∈ subLists l := by
  induction h with
  | slnil => exact List.mem_singleton.mpr rfl
  | cons a _ ih => exact List.mem_append_right _ ih
  | cons_cons a _ ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

theorem sublist_of_mem_subLists {α : Type} : ∀ {l s : List α}, s ∈ subLists l → s.Sublist l
  | [], s, h => by simp only [subLists, List.mem_singleton] at h; subst h; exact List.Sublist.slnil
  | x :: xs, s, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact (sublist_of_mem_subLists ht).cons_cons x
      · exact (sublist_of_mem_subLists h).cons x

end Ltl2tgba
