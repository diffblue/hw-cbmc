/-
  Theorems about the construction of the netlist (`Netlist.lean`):
  `Net.node` returns a node of the requested width (`Net.node_width`) and
  only appends nodes, so that the nodes built before keep their operators
  and widths (`Net.node_ext`).
-/
import synthesis.Netlist

namespace SV.Synth

open SV.Rtl

/-- `n'` extends `n`: the nodes of `n` are nodes of `n'`, unchanged. -/
def Net.Ext (n n' : Net) : Prop := ∀ i (h : i < n.nodes.size), n'.nodes[i]? = some n.nodes[i]

theorem Net.Ext.refl (n : Net) : n.Ext n := fun i h => by simp [h]

theorem Net.Ext.trans {a b c : Net} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c := by
  intro i hi
  have e1 := h1 i hi
  have hb : i < b.nodes.size := by
    rcases Nat.lt_or_ge i b.nodes.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at e1
  rw [h2 i hb]
  rw [Array.getElem?_eq_getElem hb] at e1
  exact e1

theorem Net.Ext.size {a b : Net} (h : a.Ext b) : a.nodes.size ≤ b.nodes.size := by
  rcases Nat.lt_or_ge 0 a.nodes.size with h0 | h0
  · have e := h (a.nodes.size - 1) (by omega)
    rcases Nat.lt_or_ge (a.nodes.size - 1) b.nodes.size with h1 | h1
    · omega
    · simp [Array.getElem?_eq_none h1] at e
  · omega

/-- The widths of the nodes of `n` are the same in an extension. -/
theorem Net.Ext.width {a b : Net} (h : a.Ext b) (i : Nat) (hi : i < a.nodes.size) :
    b.width i = a.width i := by
  simp [Net.width, widthIn, h i hi, Array.getElem?_eq_getElem hi]

theorem Net.push_ext (n : Net) (op : Op) (w : Nat) : n.Ext (n.push op w).1 := by
  intro i h
  simp [Net.push, Array.getElem?_push, h, Nat.ne_of_lt h]

theorem Net.raw_ext (n : Net) (op : Op) (w : Nat) : n.Ext (n.raw op w).1 := by
  unfold Net.raw
  dsimp only
  split
  · exact Net.Ext.refl n
  · intro i h
    simp [Array.getElem?_push, h, Nat.ne_of_lt h]

theorem Net.mkConst_ext (n : Net) (v w : Nat) : n.Ext (n.mkConst v w).1 := Net.raw_ext _ _ _

theorem Net.ensure_ext (n : Net) (op : Op) (w : Nat) (r : Net × Nat) (h : n.Ext r.1) :
    n.Ext (Net.ensure op w r).1 := by
  unfold Net.ensure
  split
  · exact h
  · exact h.trans (Net.push_ext _ _ _)

theorem Net.ensure_width (op : Op) (w : Nat) (r : Net × Nat) :
    (Net.ensure op w r).1.width (Net.ensure op w r).2 = w := by
  unfold Net.ensure
  split
  · rename_i h; exact beq_iff_eq.mp h
  · simp [Net.push, Net.width, widthIn]

/-- `Net.node` returns a node of width `w`. -/
theorem Net.node_width (fuel : Nat) (n : Net) (op : Op) (w : Nat) :
    (n.node fuel op w).1.width (n.node fuel op w).2 = w := by
  unfold Net.node
  exact Net.ensure_width _ _ _

theorem foldl_ext {α : Type} {β : Type} (f : Net × β → α → Net × β) (l : List α) (init : Net × β)
    (hf : ∀ (acc : Net × β) (x : α), acc.1.Ext (f acc x).1) : init.1.Ext (l.foldl f init).1 := by
  induction l generalizing init with
  | nil => exact Net.Ext.refl _
  | cons x xs ih => exact (hf init x).trans (ih (f init x))

theorem Net.ext_ite {α : Type} {c : Prop} [Decidable c] {n : Net} {a b : Net × α}
    (h1 : c → n.Ext a.1) (h2 : ¬c → n.Ext b.1) : n.Ext (if c then a else b).1 := by
  by_cases h : c
  · simp only [h, ite_true]; exact h1 h
  · simp only [h, ite_false]; exact h2 h

theorem Net.ext_raw_of {a m : Net} (h : a.Ext m) (op : Op) (w : Nat) : a.Ext (m.raw op w).1 :=
  h.trans (Net.raw_ext _ _ _)

theorem Net.ext_mkConst_of {a m : Net} (h : a.Ext m) (v w : Nat) : a.Ext (m.mkConst v w).1 :=
  h.trans (Net.raw_ext _ _ _)

theorem Net.ext_node_of {fuel : Nat}
    (ih : ∀ (n : Net) (op : Op) (w : Nat), n.Ext (Net.node fuel n op w).1) {a m : Net} (h : a.Ext m) (op : Op) (w : Nat) : a.Ext (Net.node fuel m op w).1 :=
  h.trans (ih _ _ _)

theorem foldl_ext' {α : Type} {β : Type} (f : Net × β → α → Net × β) (l : List α) (n : Net) (b : β)
    (hf : ∀ (acc : Net × β) (x : α), acc.1.Ext (f acc x).1) : n.Ext (l.foldl f (n, b)).1 :=
  foldl_ext f l (n, b) hf

theorem Net.ext_node0_of {a m : Net} (h : a.Ext m) (op : Op) (w : Nat) :
    a.Ext (Net.node 0 m op w).1 := by
  unfold Net.node; exact h.trans (Net.ensure_ext _ _ _ _ (Net.raw_ext _ _ _))

/-- `Net.node` only appends nodes. -/
theorem Net.node_ext (fuel : Nat) (n : Net) (op : Op) (w : Nat) : n.Ext (n.node fuel op w).1 := by
  induction fuel generalizing n op w with
  | zero => unfold Net.node; exact Net.ensure_ext _ _ _ _ (Net.raw_ext _ _ _)
  | succ fuel ih =>
    unfold Net.node
    apply Net.ensure_ext
    dsimp only
    -- every branch returns `n`, appends nodes (`raw`, `mkConst`), or calls
    -- `Net.node` (the induction hypothesis), possibly in a fold, on a
    -- netlist that extends `n`
    repeat' (first
      | with_reducible exact Net.Ext.refl _
      | with_reducible apply Net.ext_raw_of
      | with_reducible apply Net.ext_mkConst_of
      | with_reducible apply Net.ext_node_of ih
      | with_reducible apply Net.ext_node0_of
      | (with_reducible apply Net.ext_ite <;> intro _)
      | (with_reducible apply foldl_ext'; intro _ _; try dsimp only)
      | split)
    done

end SV.Synth
