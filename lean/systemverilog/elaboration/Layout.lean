/-
  The bit layout of packed types, as pure functions with their theorems:
  shared by constant evaluation (`elaboration/ConstEval.lean`), `svsim`
  (`simulation/Exec.lean`, `simulation/Value.lean`) and `svsynth`
  (`synthesis/Lower.lean`), for member and element selects and for the
  values of assignment patterns (10.9.2).

  * A packed structure is the concatenation of its members, the first
    member in the most significant bits (7.2.1): member `i` has the bits
    `[memberOffset true ws i, memberOffset true ws i + ws[i])`, where `ws`
    are the member widths; the fields tile the width of the structure in
    order (`structField_contig`, `structField_last`, `structField_first`,
    `structField_disjoint`).
  * The members of a packed union share the bits from the LSB (7.3.1):
    every member starts at bit 0 and is at most as wide as the union
    (`unionField_le`); the members of a hard union have the same width,
    which is the width of the union (`hardUnion_width`); a member of a soft
    union may be narrower.
  * The elements of a packed array (7.4.1) along its leading dimension
    tile its width (`leadDim_tile`); element `i` has bits
    `[offIn r i * ew, offIn r i * ew + ew)` (`selLayout_inside`,
    `selLayout_disjoint`); a part-select stays inside the array
    (`rangeLayout_inside`); the position of an element from the left bound
    (the order of the items of an assignment pattern, 10.9.1) is
    `r.width - 1 - offIn r i` (`Rng.pos_add_offIn`).
  * The value of an assignment pattern of a packed structure or union is
    the concatenation of the pieces `patternPieces`: for a structure, the
    members in order; for a union, the runs of bits set last by the
    pattern, from the members in the order in which the pattern sets them
    (default, type keys, member keys and positional items), so that the
    member set last gives each bit (`unionRuns_src`).  The pieces have the
    width of the type (`patternPieces_width`) and stay inside their
    sources (`patternPieces_src`).  In the value (`layoutOf`), the piece
    of a member of a structure is the whole member at the offset of its
    field (`structPieces_layout`), and the pieces of a union are aligned
    with their members (`unionPieces_aligned`), so that a member select of
    the member set last reads back its value (`unionPattern_readback`).
-/
import elaboration.Types

namespace SV

/-! ## Members of packed structures and unions -/

/-- The width of a packed structure (the sum of the widths `ws` of its
members, 7.2.1) or union (the width of its widest member, 7.3.1). -/
def packedTotal (isStruct : Bool) (ws : List Nat) : Nat :=
  if isStruct then ws.sum else ws.foldr max 0

/-- The offset (from the LSB) of member `i` of a packed structure (the
members after it are less significant, 7.2.1) or union (0, 7.3.1). -/
def memberOffset (isStruct : Bool) (ws : List Nat) (i : Nat) : Nat :=
  if isStruct then (ws.drop (i + 1)).sum else 0

theorem sum_take_add_drop (ws : List Nat) (i : Nat) :
    (ws.take i).sum + (ws.drop i).sum = ws.sum := by
  induction ws generalizing i with
  | nil => simp
  | cons w ws ih => cases i <;> simp [ih, Nat.add_assoc]

theorem drop_sum_eq (ws : List Nat) (i : Nat) (h : i < ws.length) :
    (ws.drop i).sum = ws[i] + (ws.drop (i + 1)).sum := by
  induction ws generalizing i with
  | nil => simp at h
  | cons w ws ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.drop_succ_cons, List.getElem_cons_succ]; exact ih i (by simp at h; omega)

/-- Every field of a member lies inside the structure or union. -/
theorem memberField_inside (b : Bool) (ws : List Nat) (i : Nat) (h : i < ws.length) :
    memberOffset b ws i + ws[i] ≤ packedTotal b ws := by
  cases b with
  | true =>
    simp only [memberOffset, packedTotal, ite_true]
    have h1 := sum_take_add_drop ws i
    have h2 := drop_sum_eq ws i h
    omega
  | false =>
    simp only [memberOffset, packedTotal, Bool.false_eq_true, ite_false, Nat.zero_add]
    induction ws generalizing i with
    | nil => simp at h
    | cons w ws ih =>
      cases i with
      | zero => simp; omega
      | succ i =>
        simp only [List.length_cons] at h
        have := ih i (by omega)
        simp only [List.getElem_cons_succ, List.foldr_cons]
        omega

/-- The fields of consecutive members of a structure are adjacent: the
next member is directly below. -/
theorem structField_contig (ws : List Nat) (i : Nat) (h : i + 1 < ws.length) :
    memberOffset true ws i = memberOffset true ws (i + 1) + ws[i + 1] := by
  simp only [memberOffset, ite_true]
  rw [drop_sum_eq ws (i + 1) h]; omega

/-- The last member of a structure is at the LSB. -/
theorem structField_last (ws : List Nat) : memberOffset true ws (ws.length - 1) = 0 := by
  simp only [memberOffset, ite_true]
  rw [List.drop_eq_nil_of_le (by omega)]; rfl

/-- The first member of a structure ends at its MSB. -/
theorem structField_first (ws : List Nat) (h : 0 < ws.length) :
    memberOffset true ws 0 + ws[0] = packedTotal true ws := by
  simp only [memberOffset, packedTotal, ite_true]
  have := drop_sum_eq ws 0 h
  simp only [List.drop_zero] at this; omega

/-- The fields of different members of a structure are disjoint: a later
member is below an earlier one. -/
theorem structField_disjoint (ws : List Nat) (i j : Nat) (hij : i < j) (hj : j < ws.length) :
    memberOffset true ws j + ws[j] ≤ memberOffset true ws i := by
  simp only [memberOffset, ite_true]
  have e1 : ws.drop (i + 1) = (ws.drop (i + 1)).take (j - i - 1) ++ ws.drop j := by
    conv => lhs; rw [← List.take_append_drop (j - i - 1) (ws.drop (i + 1))]
    rw [List.drop_drop]
    congr 2; omega
  rw [e1, List.sum_append, drop_sum_eq ws j hj]
  omega

/-- The members of a union start at bit 0 and are at most as wide as the
union (7.3.1). -/
theorem unionField_le (ws : List Nat) (i : Nat) (h : i < ws.length) :
    memberOffset false ws i = 0 ∧ ws[i] ≤ packedTotal false ws := by
  refine ⟨by simp [memberOffset], ?_⟩
  have := memberField_inside false ws i h
  simpa [memberOffset] using this

/-- The members of a hard union all have the same width (7.3.1), which is
the width of the union. -/
theorem hardUnion_width (ws : List Nat) (w : Nat) (hne : ws ≠ []) (h : ∀ x ∈ ws, x = w) :
    packedTotal false ws = w := by
  simp only [packedTotal, Bool.false_eq_true, ite_false]
  induction ws with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hx := h x (by simp)
    cases xs with
    | nil => simp; omega
    | cons y ys =>
      have := ih (by simp) (fun z hz => h z (by simp_all))
      rw [this]; omega

/-! ## The widths of packed structures and unions -/

/-- The widths of the members. -/
def memberWidths (ms : Members) : List Nat := ms.toList.map (·.2.width)

theorem membersInfo_width (b : Bool) :
    ∀ (ms : Members) (w : Nat) (fs : Bool), membersInfo b ms = some (w, fs) →
      w = packedTotal b (memberWidths ms)
  | .nil, w, fs, h => by
    simp [membersInfo] at h
    cases b <;> simp [packedTotal, memberWidths, Members.toList, ← h.1]
  | .cons n t r, w, fs, h => by
    simp only [membersInfo] at h
    split at h
    · rename_i i w' fs' ht hr
      have ih := membersInfo_width b r w' fs' hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hw : t.width = i.width := by simp [Ty.width, ht]
      cases b <;>
        simp_all [packedTotal, memberWidths, Members.toList]
    · simp at h

/-- The width of an integral packed structure is the sum of the widths of
its members, the width of a packed union the width of its widest member. -/
theorem Ty.width_struct (n : Option String) (k : StructKind) (s : Bool) (ms : Members)
    (h : (Ty.struct n k true s ms).isIntegral) :
    (Ty.struct n k true s ms).width = packedTotal (k == .struct) (memberWidths ms) := by
  simp only [Ty.isIntegral, Ty.intInfo?] at h
  simp only [Ty.width, Ty.intInfo?]
  cases hm : membersInfo (k == .struct) ms with
  | none => simp [hm] at h
  | some p =>
    obtain ⟨w, fs⟩ := p
    simp [membersInfo_width _ ms w fs hm]

/-! ## Member selects -/

/-- Offset, width and type of a member of a packed structure or union;
index and type of a member of an unpacked structure. -/
def memberLayout (t : Ty) (f : String) : Option (Int × Nat × Ty) :=
  match t with
  | .struct _ k _ _ ms =>
    let l := ms.toList
    match l.findIdx? (·.1 == f) with
    | some idx =>
      let mt := (l[idx]!).2
      some ((memberOffset (k == .struct) (memberWidths ms) idx : Nat), mt.width, mt)
    | none => none
  | _ => none

def memberIndex (t : Ty) (f : String) : Option (Nat × Ty) :=
  match t with
  | .struct _ _ _ _ ms =>
    let l := ms.toList
    (l.findIdx? (·.1 == f)).map fun i => (i, (l[i]!).2)
  | _ => none

/-- A member select of an integral packed structure or union reads bits
inside the value, as wide as the type of the member. -/
theorem memberLayout_inside (n : Option String) (k : StructKind) (s : Bool) (ms : Members)
    (f : String) (off : Int) (w : Nat) (mt : Ty)
    (hi : (Ty.struct n k true s ms).isIntegral)
    (h : memberLayout (.struct n k true s ms) f = some (off, w, mt)) :
    0 ≤ off ∧ off.toNat + w ≤ (Ty.struct n k true s ms).width ∧ w = mt.width := by
  rw [Ty.width_struct n k s ms hi]
  simp only [memberLayout] at h
  split at h
  · rename_i idx hidx
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hl : idx < ms.toList.length := (List.findIdx?_eq_some_iff_getElem.mp hidx).1
    have hl' : idx < (memberWidths ms).length := by simp [memberWidths, hl]
    have := memberField_inside (k == .struct) (memberWidths ms) idx hl'
    have hw : (memberWidths ms)[idx] = (ms.toList[idx]!).2.width := by
      simp [memberWidths, getElem!_pos, hl]
    subst h1 h2 h3
    refine ⟨by omega, ?_, rfl⟩
    simp only [Int.toNat_natCast]
    omega
  · simp at h

/-! ## Packed arrays -/

/-- Bit offset of index `i` within the packed dimension `r` (in elements
from the right bound). -/
def offIn (r : Rng) (i : Int) : Int := if r.msb ≥ r.lsb then i - r.lsb else r.lsb - i

def inRng (r : Rng) (i : Int) : Bool := min r.msb r.lsb ≤ i && i ≤ max r.msb r.lsb

/-- The position of index `i` from the left bound of `r`: the order of the
items of an assignment pattern (10.9.1), of the operands of a
concatenation, and of the elements of an unpacked array (7.4.6). -/
def Rng.pos (r : Rng) (i : Int) : Int := if r.msb ≥ r.lsb then r.msb - i else i - r.msb

/-- The element at position `p` from the left bound is element
`r.width - 1 - p` from the right bound. -/
theorem Rng.pos_add_offIn (r : Rng) (i : Int) : r.pos i + offIn r i = r.width - 1 := by
  simp only [Rng.pos, offIn, Rng.width]
  split <;> omega

/-- The indices in range are the offsets `0 .. r.width - 1`. -/
theorem offIn_range (r : Rng) (i : Int) (h : inRng r i = true) :
    0 ≤ offIn r i ∧ offIn r i < r.width := by
  simp only [inRng, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [offIn, Rng.width]
  split <;> omega

theorem offIn_inj (r : Rng) (i j : Int) (h : offIn r i = offIn r j) : i = j := by
  simp only [offIn] at h
  split at h <;> omega

/-- Leading packed dimension of an integral type and the width of its
elements. -/
def leadDim (t : Ty) : Rng × Nat :=
  match t with
  | .logic _ _ (r :: rest) => (r, dimsWidth rest)
  | .packedArr e (r :: rest) => (r, e.width * dimsWidth rest)
  | t => (⟨(t.width : Int) - 1, 0⟩, 1)

/-- Offset and width of the element `t[i]`, if `i` is in range. -/
def selLayout (t : Ty) (i : Int) : Option (Int × Nat) :=
  let (r, ew) := leadDim t
  if inRng r i then some (offIn r i * ew, ew) else none

/-- Offset and width of the part-select `t[m:l]`. -/
def rangeLayout (t : Ty) (m l : Int) : Int × Nat :=
  let (r, ew) := leadDim t
  (min (offIn r m) (offIn r l) * ew, ((m - l).natAbs + 1) * ew)

/-- Position of index `i` in an unpacked dimension (0 is the left bound). -/
def arrPos (d : UDim) (i : Int) : Int :=
  match d with
  | .range r => if r.msb ≤ r.lsb then i - r.msb else r.msb - i
  | _ => i

/-- The elements of the leading dimension tile the width of an integral
type (7.4.1). -/
theorem leadDim_tile (t : Ty) (h : 0 < t.width) : (leadDim t).1.width * (leadDim t).2 = t.width := by
  unfold leadDim
  split
  · simp [Ty.width, Ty.intInfo?, dimsWidth]
  · rename_i e r rest
    cases he : e.intInfo? with
    | none => simp [Ty.width, Ty.intInfo?, he]
    | some i =>
      simp only [Ty.width, Ty.intInfo?, he, Option.map_some, Option.getD_some, dimsWidth,
        List.foldr_cons]
      rw [Nat.mul_left_comm]
  · simp only [Rng.width, Nat.mul_one]; omega

/-- An element select reads bits inside the value. -/
theorem selLayout_inside (t : Ty) (i : Int) (off : Int) (ew : Nat) (hw : 0 < t.width)
    (h : selLayout t i = some (off, ew)) : 0 ≤ off ∧ off.toNat + ew ≤ t.width := by
  have ht := leadDim_tile t hw
  simp only [selLayout] at h
  revert h ht
  obtain ⟨r, e⟩ := leadDim t
  intro h ht
  dsimp only at ht h
  split at h
  · rename_i hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    have ⟨a, b⟩ := offIn_range r i hr
    obtain ⟨k, hk⟩ : ∃ k : Nat, offIn r i = k := ⟨(offIn r i).toNat, by omega⟩
    rw [hk] at b ⊢
    have : (k : Int) * (e : Int) = ((k * e : Nat) : Int) := by simp
    rw [this]
    refine ⟨by omega, ?_⟩
    simp only [Int.toNat_natCast]
    have hk1 : k + 1 ≤ r.width := by omega
    rw [← ht]
    calc k * e + e = (k + 1) * e := by rw [Nat.succ_mul]
      _ ≤ r.width * e := Nat.mul_le_mul_right _ hk1
  · simp at h

/-- The selects of different elements read disjoint bits. -/
theorem selLayout_disjoint (t : Ty) (i j : Int) (oi oj : Int) (ew : Nat) (hij : i ≠ j)
    (hi : selLayout t i = some (oi, ew)) (hj : selLayout t j = some (oj, ew)) :
    oi + ew ≤ oj ∨ oj + ew ≤ oi := by
  simp only [selLayout] at hi hj
  revert hi hj
  obtain ⟨r, e⟩ := leadDim t
  intro hi hj
  split at hi <;> split at hj <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi hj
  obtain ⟨h1, h2⟩ := hi
  obtain ⟨h3, _⟩ := hj
  subst h1 h3 h2
  have hne : offIn r i ≠ offIn r j := fun h => hij (offIn_inj r i j h)
  rcases Int.lt_or_gt_of_ne hne with hl | hl
  · left
    have : (offIn r i + 1) * (e : Int) ≤ offIn r j * e :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.one_mul] at this; exact this
  · right
    have : (offIn r j + 1) * (e : Int) ≤ offIn r i * e :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.one_mul] at this; exact this

/-- A part-select with bounds in range reads bits inside the value. -/
theorem rangeLayout_inside (t : Ty) (m l : Int) (hw : 0 < t.width)
    (hm : inRng (leadDim t).1 m = true) (hl : inRng (leadDim t).1 l = true) :
    0 ≤ (rangeLayout t m l).1 ∧ (rangeLayout t m l).1.toNat + (rangeLayout t m l).2 ≤ t.width := by
  have ht := leadDim_tile t hw
  simp only [rangeLayout]
  revert hm hl ht
  obtain ⟨r, e⟩ := leadDim t
  intro hm hl ht
  simp only at hm hl ht ⊢
  have ⟨a1, b1⟩ := offIn_range r m hm
  have ⟨a2, b2⟩ := offIn_range r l hl
  have hd : (m - l).natAbs = (offIn r m - offIn r l).natAbs := by
    simp only [offIn]; split <;> omega
  obtain ⟨k, hk⟩ : ∃ k : Nat, min (offIn r m) (offIn r l) = k :=
    ⟨(min (offIn r m) (offIn r l)).toNat, by omega⟩
  have hkd : k + (m - l).natAbs + 1 ≤ r.width := by omega
  rw [hk]
  have : (k : Int) * (e : Int) = ((k * e : Nat) : Int) := by simp
  rw [this]
  refine ⟨by omega, ?_⟩
  simp only [Int.toNat_natCast]
  rw [← ht, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-! ## Values of assignment patterns of packed structures and unions -/

/-- The runs of bits of the value of an assignment pattern of a packed
union of width `total` with member widths `ws`, from the LSB, where `rev`
lists the members set by the pattern, the one set last first:
`(some j, lo, hi)` are the bits `[lo, hi)` of member `j`, `(none, lo, hi)`
bits of the default value.  Each member set covers the bits from the LSB
up to its width (7.3.1), so a bit comes from the member set last that is
wide enough (`unionRuns_src`). -/
def unionRuns (total : Nat) (ws : List Nat) : List Nat → Nat → List (Option Nat × Nat × Nat)
  | [], cov => if cov < total then [(none, cov, total)] else []
  | j :: rest, cov =>
    let w := min (ws.getD j 0) total
    if cov < w then (some j, cov, w) :: unionRuns total ws rest w
    else unionRuns total ws rest cov

/-- Runs that tile the bits `[a, b)` in order, each with at least one bit. -/
def RunsTile : List (α × Nat × Nat) → Nat → Nat → Prop
  | [], a, b => a = b
  | (_, lo, hi) :: rs, a, b => lo = a ∧ lo < hi ∧ RunsTile rs hi b

theorem RunsTile.sum : ∀ (rs : List (α × Nat × Nat)) (a b : Nat), RunsTile rs a b →
    a ≤ b ∧ (rs.map fun r => r.2.2 - r.2.1).sum = b - a
  | [], a, b, h => by simp [RunsTile] at h; simp [h]
  | (_, lo, hi) :: rs, a, b, h => by
    simp only [RunsTile] at h
    have := RunsTile.sum rs hi b h.2.2
    simp only [List.map_cons, List.sum_cons]
    omega

theorem unionRuns_tile (total : Nat) (ws : List Nat) :
    ∀ (rev : List Nat) (cov : Nat), cov ≤ total → RunsTile (unionRuns total ws rev cov) cov total
  | [], cov, h => by
    simp only [unionRuns]
    split
    · simp [RunsTile]; omega
    · simp [RunsTile]; omega
  | j :: rest, cov, h => by
    simp only [unionRuns]
    split
    · rename_i hc
      exact ⟨rfl, hc, unionRuns_tile total ws rest _ (by omega)⟩
    · exact unionRuns_tile total ws rest cov h

theorem unionRuns_ge (total : Nat) (ws : List Nat) :
    ∀ (rev : List Nat) (cov : Nat) (x : Option Nat × Nat × Nat),
      x ∈ unionRuns total ws rev cov → cov ≤ x.2.1
  | [], cov, x, h => by
    simp only [unionRuns] at h
    split at h <;> simp_all
  | j :: rest, cov, x, h => by
    simp only [unionRuns] at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := unionRuns_ge total ws rest _ x h; omega
    · exact unionRuns_ge total ws rest cov x h

/-- The runs of a member lie inside the member and the union. -/
theorem unionRuns_inside (total : Nat) (ws : List Nat) :
    ∀ (rev : List Nat) (cov : Nat) (j lo hi : Nat),
      (some j, lo, hi) ∈ unionRuns total ws rev cov → j ∈ rev ∧ hi ≤ ws.getD j 0 ∧ hi ≤ total
  | [], cov, j, lo, hi, h => by
    simp only [unionRuns] at h
    split at h <;> simp_all
  | k :: rest, cov, j, lo, hi, h => by
    simp only [unionRuns] at h
    split at h
    · simp only [List.mem_cons, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · exact ⟨List.mem_cons_self .., Nat.min_le_left _ _, Nat.min_le_right _ _⟩
      · have := unionRuns_inside total ws rest _ j lo hi h
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · have := unionRuns_inside total ws rest cov j lo hi h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- The semantics of the pieces of a union: bit `b` of the value comes
from the member set last that has bit `b` (the first of `rev`), or from
the default value if no member set has it. -/
theorem unionRuns_src (total : Nat) (ws : List Nat) :
    ∀ (rev : List Nat) (cov b : Nat) (x : Option Nat × Nat × Nat),
      x ∈ unionRuns total ws rev cov → x.2.1 ≤ b → b < x.2.2 → b < total →
      x.1 = rev.find? (fun j => decide (b < ws.getD j 0))
  | [], cov, b, x, h, _, _, _ => by
    simp only [unionRuns] at h
    split at h <;> simp_all
  | j :: rest, cov, b, x, h, h1, h2, h3 => by
    simp only [unionRuns] at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp only at h1 h2 ⊢
        have : b < ws.getD j 0 := by omega
        simp only [List.find?_cons, this, decide_true]
      · have hg := unionRuns_ge total ws rest _ x h
        have : ¬ b < ws.getD j 0 := by omega
        simp only [List.find?_cons, this, decide_false]
        exact unionRuns_src total ws rest _ b x h h1 h2 h3
    · rename_i hc
      have hg := unionRuns_ge total ws rest _ x h
      have : ¬ b < ws.getD j 0 := by omega
      simp only [List.find?_cons, this, decide_false]
      exact unionRuns_src total ws rest cov b x h h1 h2 h3

/-- A piece of the value of an assignment pattern: `width` bits from bit
`lo` of member `src`, or of the default value of the type (`none`). -/
structure Piece where
  src   : Option Nat
  lo    : Nat
  width : Nat
  deriving Repr, Inhabited

/-- The pieces of the value of an assignment pattern of a packed structure
or union with member widths `ws`, most significant first, where `ord`
lists the members in the order in which the pattern sets them. -/
def patternPieces (isStruct : Bool) (ws : List Nat) (ord : List Nat) : List Piece :=
  if isStruct then
    ((List.range ws.length).map fun j => ({ src := some j, lo := 0, width := ws.getD j 0 } : Piece)).filter
      (0 < ·.width)
  else
    (unionRuns (packedTotal false ws) ws ord.reverse 0).reverse.map fun (s, lo, hi) =>
      { src := s, lo, width := hi - lo }

theorem sum_range_getD (ws : List Nat) :
    ((List.range ws.length).map fun j => ws.getD j 0).sum = ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, List.sum_cons]
    simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]

theorem sum_filter_pos (l : List Piece) :
    ((l.filter (0 < ·.width)).map (·.width)).sum = (l.map (·.width)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases h : 0 < p.width
    · simp [h, ih]
    · simp [h, ih]; omega

/-- The pieces of the value of an assignment pattern have the width of
the structure or union. -/
theorem patternPieces_width (isStruct : Bool) (ws : List Nat) (ord : List Nat) :
    ((patternPieces isStruct ws ord).map (·.width)).sum = packedTotal isStruct ws := by
  cases isStruct with
  | true =>
    simp only [patternPieces, ite_true]
    rw [sum_filter_pos, List.map_map]
    simp only [Function.comp_def, packedTotal, ite_true]
    exact sum_range_getD ws
  | false =>
    simp only [patternPieces, Bool.false_eq_true, ite_false, List.map_map]
    have := RunsTile.sum _ _ _ (unionRuns_tile (packedTotal false ws) ws ord.reverse 0 (Nat.zero_le _))
    simp only [List.map_reverse, List.sum_reverse]
    simp only [Function.comp_def] at this ⊢
    exact this.2.trans (Nat.sub_zero _)

/-- Every piece has at least one bit. -/
theorem patternPieces_pos (isStruct : Bool) (ws : List Nat) (ord : List Nat) :
    ∀ p ∈ patternPieces isStruct ws ord, 0 < p.width := by
  intro p hp
  cases isStruct with
  | true =>
    simp only [patternPieces, ite_true, List.mem_filter] at hp
    exact of_decide_eq_true hp.2
  | false =>
    simp only [patternPieces, Bool.false_eq_true, ite_false, List.mem_map, List.mem_reverse] at hp
    obtain ⟨⟨s, lo, hi⟩, hm, rfl⟩ := hp
    have ht := unionRuns_tile (packedTotal false ws) ws ord.reverse 0 (Nat.zero_le _)
    exact Nat.sub_pos_of_lt (runsTile_lt _ _ _ ht _ hm)
where
  runsTile_lt : ∀ (rs : List (Option Nat × Nat × Nat)) (a b : Nat), RunsTile rs a b →
      ∀ x ∈ rs, x.2.1 < x.2.2
    | [], _, _, _, _, hx => by simp at hx
    | (_, lo, hi) :: rs, a, b, h, x, hx => by
      simp only [RunsTile] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.2.1
      · exact runsTile_lt rs hi b h.2.2 x hx

/-- The pieces of a member stay inside the member; the pieces of the
default value inside the type. -/
theorem patternPieces_src (isStruct : Bool) (ws : List Nat) (ord : List Nat) :
    ∀ p ∈ patternPieces isStruct ws ord,
      (∀ j, p.src = some j → j < ws.length ∧ p.lo + p.width ≤ ws.getD j 0) ∧
      p.lo + p.width ≤ packedTotal isStruct ws := by
  intro p hp
  cases isStruct with
  | true =>
    simp only [patternPieces, ite_true, List.mem_filter, List.mem_map, List.mem_range] at hp
    obtain ⟨⟨j, hj, rfl⟩, _⟩ := hp
    refine ⟨fun j' h => ?_, ?_⟩
    · simp only [Option.some.injEq] at h
      subst h; simp [hj]
    · have := memberField_inside true ws j hj
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some]
      omega
  | false =>
    simp only [patternPieces, Bool.false_eq_true, ite_false, List.mem_map, List.mem_reverse] at hp
    obtain ⟨⟨s, lo, hi⟩, hm, rfl⟩ := hp
    have ht := unionRuns_tile (packedTotal false ws) ws ord.reverse 0 (Nat.zero_le _)
    have hlt := patternPieces_pos.runsTile_lt _ _ _ ht _ hm
    have hle := runsTile_le _ _ _ ht _ hm
    simp only at hlt hle ⊢
    refine ⟨fun j h => ?_, by omega⟩
    subst h
    have := unionRuns_inside _ ws ord.reverse 0 j lo hi hm
    refine ⟨Nat.lt_of_not_le fun hj => ?_, by omega⟩
    have : ws.getD j 0 = 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
    omega
where
  runsTile_le : ∀ (rs : List (Option Nat × Nat × Nat)) (a b : Nat), RunsTile rs a b →
      ∀ x ∈ rs, x.2.2 ≤ b
    | [], _, _, _, _, hx => by simp at hx
    | (_, lo, hi) :: rs, a, b, h, x, hx => by
      simp only [RunsTile] at h
      have := (RunsTile.sum rs hi b h.2.2).1
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact this
      · exact runsTile_le rs hi b h.2.2 x hx

/-! ## The pieces in the value -/

/-- The pieces of a value (most significant first) with their offsets
from the LSB. -/
def layoutOf : List Piece → List (Piece × Nat)
  | [] => []
  | p :: ps => (p, (ps.map (·.width)).sum) :: layoutOf ps

theorem layoutOf_append_single (l : List Piece) (p : Piece) :
    layoutOf (l ++ [p]) = (layoutOf l).map (fun q => (q.1, q.2 + p.width)) ++ [(p, 0)] := by
  induction l with
  | nil => simp [layoutOf]
  | cons q l ih => simp [layoutOf, ih, Nat.add_comm]

theorem layoutOf_runs : ∀ (rs : List (Option Nat × Nat × Nat)) (a b : Nat), RunsTile rs a b →
    ∀ x ∈ layoutOf ((rs.map fun (s, lo, hi) => ({ src := s, lo, width := hi - lo } : Piece)).reverse),
      x.1.lo = x.2 + a
  | [], _, _, _, x, hx => by simp [layoutOf] at hx
  | (s, lo, hi) :: rs, a, b, h, x, hx => by
    simp only [RunsTile] at h
    obtain ⟨rfl, hlt, ht⟩ := h
    simp only [List.map_cons, List.reverse_cons, layoutOf_append_single, List.mem_append,
      List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · have := layoutOf_runs rs hi b ht y hy
      simp only; omega
    · simp

/-- The pieces of the value of an assignment pattern of a packed union are
aligned: a piece at offset `off` takes the bits from bit `off` of its
member (or of the default value).  With `unionRuns_src`, bit `b` of the
value is bit `b` of the member set last that has bit `b` (7.3.1). -/
theorem unionPieces_aligned (ws ord : List Nat) :
    ∀ x ∈ layoutOf (patternPieces false ws ord), x.1.lo = x.2 := by
  intro x hx
  simp only [patternPieces, Bool.false_eq_true, ite_false] at hx
  have := layoutOf_runs _ 0 _ (unionRuns_tile (packedTotal false ws) ws ord.reverse 0 (Nat.zero_le _))
  rw [List.map_reverse] at hx
  have h := this x hx
  omega

/-- A member select of the member set last by an assignment pattern of a
packed union reads its value: every bit `b` below its width (and the
width of the union) comes from that member. -/
theorem unionPattern_readback (total : Nat) (ws ord : List Nat) (j b : Nat)
    (hlast : ord.getLast? = some j) (hb : b < ws.getD j 0) (ht : b < total)
    (x : Option Nat × Nat × Nat) (hx : x ∈ unionRuns total ws ord.reverse 0)
    (h1 : x.2.1 ≤ b) (h2 : b < x.2.2) : x.1 = some j := by
  rw [unionRuns_src total ws ord.reverse 0 b x hx h1 h2 ht]
  rw [List.getLast?_eq_head?_reverse] at hlast
  revert hb
  cases hr : ord.reverse with
  | nil => simp [hr] at hlast
  | cons k rest =>
    simp only [hr, List.head?_cons, Option.some.injEq] at hlast
    subst hlast
    intro hb
    simp only [List.find?_cons, hb, decide_true]

theorem sum_range'_getD (ws : List Nat) : ∀ (k s : Nat), s + k = ws.length →
    ((List.range' s k).map fun j => ws.getD j 0).sum = (ws.drop s).sum
  | 0, s, h => by simp [List.drop_eq_nil_of_le (by omega : ws.length ≤ s)]
  | k + 1, s, h => by
    simp only [List.range'_succ, List.map_cons, List.sum_cons]
    rw [sum_range'_getD ws k (s + 1) (by omega), drop_sum_eq ws s (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : s < ws.length)]

theorem structLayout_aux (ws : List Nat) : ∀ (k s : Nat), s + k = ws.length →
    ∀ x ∈ layoutOf (((List.range' s k).map fun j =>
        ({ src := some j, lo := 0, width := ws.getD j 0 } : Piece)).filter (0 < ·.width)),
      ∃ j, x.1.src = some j ∧ j < ws.length ∧ x.1.lo = 0 ∧ x.1.width = ws.getD j 0 ∧
        x.2 = memberOffset true ws j
  | 0, _, _, x, hx => by simp [layoutOf] at hx
  | k + 1, s, h, x, hx => by
    simp only [List.range'_succ, List.map_cons, List.filter_cons] at hx
    have hrest := structLayout_aux ws k (s + 1) (by omega)
    split at hx
    · simp only [layoutOf, List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨s, rfl, by omega, rfl, rfl, ?_⟩
        simp only [memberOffset, ite_true]
        rw [sum_filter_pos, List.map_map]
        exact sum_range'_getD ws k (s + 1) (by omega)
      · exact hrest x hx
    · exact hrest x hx

/-- The pieces of the value of an assignment pattern of a packed structure
are its members, each at its whole width, at the offset of its field
(7.2.1): a member select reads back the value set by the pattern. -/
theorem structPieces_layout (ws ord : List Nat) :
    ∀ x ∈ layoutOf (patternPieces true ws ord),
      ∃ j, x.1.src = some j ∧ j < ws.length ∧ x.1.lo = 0 ∧ x.1.width = ws.getD j 0 ∧
        x.2 = memberOffset true ws j := by
  intro x hx
  simp only [patternPieces, ite_true] at hx
  rw [List.range_eq_range'] at hx
  exact structLayout_aux ws ws.length 0 (by omega) x hx

end SV
