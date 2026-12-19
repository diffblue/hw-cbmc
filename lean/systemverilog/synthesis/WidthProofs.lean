/-
  The width checks of `mk` (`synthesis/Synth.lean`) pass for the nodes
  built by `concatN`, `buildSegs`, `resize`, `extractPad`, the streaming
  concatenations (`streamValue`) and the lowering of assignment patterns
  of packed structures and unions (`packPieces`, `synthesis/Lower.lean`):
  these functions always succeed and return a node of the stated width.

  The remaining run-time checks of `mk` are for nodes whose operands are
  values of variables in the symbolic state of a procedure (the writes of
  parts of variables, `writeLeaf`, and the drivers of parts of signals,
  `synthesis/Design.lean`): that those have the widths of their variables
  is an invariant of the whole synthesis, which is not proved.

  The theorems are about the state monad `SM` of the synthesis: `x s =
  .ok (i, s')` says that `x` succeeds from state `s` with result `i` and
  state `s'`.  `Net.Ext` (`synthesis/NodeWidth.lean`) says that the
  netlist is only extended, so that the widths of the nodes built before
  are unchanged.
-/
import synthesis.Lower
import synthesis.NodeWidth

set_option linter.unusedSimpArgs false

namespace SV.Synth

open SV SV.Rtl

/-- Unfold the state monad. -/
macro "sm_simp" : tactic => `(tactic| simp only [bind, StateT.bind, get, getThe, MonadStateOf.get,
  StateT.get, pure, StateT.pure, Except.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
  Except.bind])

theorem Net.width_pos_lt {n : Net} {a : Nat} (h : 0 < n.width a) : a < n.nodes.size := by
  simp only [Net.width, widthIn] at h
  rcases Nat.lt_or_ge a n.nodes.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

/-- The widths of the nodes with at least one bit are the same in an
extension. -/
theorem Net.Ext.width_of_pos {a b : Net} (h : a.Ext b) {i : Nat} (hi : 0 < a.width i) :
    b.width i = a.width i := h.width i (Net.width_pos_lt hi)

/-- `x` succeeds from state `s` with a node of width `w`, in an extension
of the netlist of `s`. -/
def Builds (x : SM Nat) (s : SynSt) (w : Nat) : Prop :=
  ∃ i s', x s = .ok (i, s') ∧ s.net.Ext s'.net ∧ s'.net.width i = w

theorem mk_ok (op : Op) (w : Nat) (s : SynSt) (h : s.net.checkOp op w = none) :
    mk op w s = .ok ((s.net.node simpFuel op w).2, { s with net := (s.net.node simpFuel op w).1 }) := by
  simp [mk, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind]

theorem wOf_ok (i : Nat) (s : SynSt) : wOf i s = .ok (s.net.width i, s) := rfl

/-- A node that passes the width checks is built, with its width. -/
theorem mk_builds (op : Op) (w : Nat) (s : SynSt) (h : s.net.checkOp op w = none) :
    Builds (mk op w) s w :=
  ⟨_, _, mk_ok op w s h, Net.node_ext _ _ _ _, Net.node_width _ _ _ _⟩

theorem checkOp_other (net : Net) (op : Op) (w : Nat) (hw : 0 < w)
    (h1 : ∀ ps, op ≠ .concat ps) (h2 : ∀ a lo, op ≠ .extract a lo) : net.checkOp op w = none := by
  have : (w == 0) = false := by simp; omega
  cases op with
  | concat ps => exact absurd rfl (h1 ps)
  | extract a lo => exact absurd rfl (h2 a lo)
  | _ => simp [Net.checkOp, this]

/-- The check of an extraction passes for bits inside the node. -/
theorem checkOp_extract (net : Net) (a lo w : Nat) (hw : 0 < w) (h : lo + w ≤ net.width a) :
    net.checkOp (.extract a lo) w = none := by
  unfold Net.checkOp
  have : (w == 0) = false := by simp; omega
  simp only [this, Bool.false_eq_true, ite_false]
  simp only [gt_iff_lt, ite_eq_right_iff, reduceCtorEq, imp_false, Nat.not_lt]
  exact h

/-- The check of a concatenation passes at the sum of the widths. -/
theorem checkOp_concat (net : Net) (ps : List Nat) (h : 0 < (ps.map net.width).sum) :
    net.checkOp (.concat ps) (ps.map net.width).sum = none := by
  unfold Net.checkOp
  have : ((ps.map net.width).sum == 0) = false := by simp; omega
  simp [this]

theorem cnst_builds (v w : Nat) (s : SynSt) (hw : 0 < w) : Builds (cnst v w) s w :=
  mk_builds _ _ s (checkOp_other _ _ _ hw (fun _ => by simp) (fun _ _ => by simp))

/-- `zero w` is a node of `max w 1` bits. -/
theorem zero_builds (w : Nat) (s : SynSt) : Builds (zero w) s (max w 1) :=
  cnst_builds 0 (max w 1) s (by omega)

/-- `concatN` succeeds, with the sum of the widths of its operands (a
1-bit node if they have no bits). -/
theorem concatN_builds (ps : List Nat) (s : SynSt) :
    Builds (concatN ps) s (if (ps.map s.net.width).sum = 0 then 1 else (ps.map s.net.width).sum) := by
  by_cases h : (ps.map s.net.width).sum = 0
  · obtain ⟨i, s', h1, h2, h3⟩ := zero_builds 1 s
    refine ⟨i, s', ?_, h2, by simp [h, h3]⟩
    unfold concatN; sm_simp; simp only [h]; exact h1
  · obtain ⟨i, s', h1, h2, h3⟩ := mk_builds _ _ s (checkOp_concat s.net ps (by omega))
    refine ⟨i, s', ?_, h2, by simp [h, h3]⟩
    unfold concatN; sm_simp
    have : ((ps.map s.net.width).sum == 0) = false := by simp; omega
    simp only [this, Bool.false_eq_true, ite_false]; exact h1

/-- Segments of at least one bit inside their nodes. -/
def SegsOk (net : Net) (segs : List Seg) : Prop :=
  ∀ seg ∈ segs, 0 < seg.2 ∧ ∀ a lo, seg.1 = some (a, lo) → lo + seg.2 ≤ net.width a

theorem SegsOk.mono {a b : Net} (h : a.Ext b) {segs : List Seg} (hs : SegsOk a segs) : SegsOk b segs := by
  intro seg hm
  obtain ⟨h1, h2⟩ := hs seg hm
  refine ⟨h1, fun x lo hx => ?_⟩
  have := h2 x lo hx
  rw [h.width_of_pos (by omega)]; exact this

/-- `buildSegs` succeeds for segments inside their nodes, and its nodes
have the lengths of the segments. -/
theorem buildSegs_ok : ∀ (segs : List Seg) (s : SynSt), SegsOk s.net segs →
    ∃ is s', buildSegs segs s = .ok (is, s') ∧ s.net.Ext s'.net ∧
      is.map s'.net.width = segs.map (·.2)
  | [], s, _ => ⟨[], s, rfl, Net.Ext.refl _, rfl⟩
  | seg :: rest, s, h => by
    have ⟨hlen, hin⟩ := h seg (by simp)
    have hx : Builds (buildSegs.buildSeg seg) s seg.2 := by
      obtain ⟨src, len⟩ := seg
      cases src with
      | some p =>
        obtain ⟨a, lo⟩ := p
        exact mk_builds _ _ s (checkOp_extract _ _ _ _ hlen (hin a lo rfl))
      | none =>
        have := zero_builds len s
        simp only at hlen
        rwa [Nat.max_eq_left hlen] at this
    obtain ⟨x, s1, e1, x1, w1⟩ := hx
    have hr : SegsOk s1.net rest := SegsOk.mono x1 (fun seg hm => h seg (by simp [hm]))
    obtain ⟨is, s2, e2, x2, w2⟩ := buildSegs_ok rest s1 hr
    refine ⟨x :: is, s2, ?_, x1.trans x2, ?_⟩
    · simp only [buildSegs]; sm_simp; rw [e1]; simp only; rw [e2]
    · simp only [List.map_cons, w2, List.cons.injEq, and_true]
      rw [x2.width_of_pos (by omega), w1]

/-- `resize` to a positive width succeeds, with that width. -/
theorem resize_builds (n w : Nat) (signed : Bool) (s : SynSt) (hw : 0 < w) :
    Builds (resize n w signed) s w := by
  by_cases h1 : w = s.net.width n
  · refine ⟨n, s, ?_, Net.Ext.refl _, h1.symm⟩
    unfold resize wOf; sm_simp; simp [h1]; rfl
  · have hw0 : (w == 0) = false := by simp; omega
    have hne : (w == s.net.width n) = false := by simp; omega
    by_cases h2 : w < s.net.width n
    · obtain ⟨i, s', e, x, wi⟩ := mk_builds (.extract n 0) w s (checkOp_extract _ _ _ _ hw (by omega))
      refine ⟨i, s', ?_, x, wi⟩
      unfold resize wOf; sm_simp; simp only [hne, hw0, h2, Bool.false_eq_true, ite_false, ite_true,
        decide_true]
      exact e
    · obtain ⟨i, s', e, x, wi⟩ := mk_builds (if signed then .sext n else .zext n) w s
        (checkOp_other _ _ _ hw (fun _ => by split <;> simp) (fun _ _ => by split <;> simp))
      refine ⟨i, s', ?_, x, wi⟩
      unfold resize wOf; sm_simp; simp only [hne, hw0, h2, Bool.false_eq_true, ite_false,
        decide_false]
      exact e

/-! ## `extractPad` -/

theorem padRuns_pos (off : Int) (w wn : Nat) :
    ∀ (fuel k : Nat), ∀ r ∈ padRuns off w wn fuel k, 0 < r.2
  | 0, _, r, h => by simp [padRuns] at h
  | fuel + 1, k, r, h => by
    simp only [padRuns] at h
    split at h
    · split at h
      · simp only [List.mem_cons] at h
        rcases h with rfl | h
        · simp only; split <;> omega
        · exact padRuns_pos off w wn fuel _ r h
      · rename_i hk hi
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hi
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · simp only; omega
        · exact padRuns_pos off w wn fuel _ r h
    · simp at h

/-- The runs of `extractPad` have `w` bits in all. -/
theorem padRuns_sum (off : Int) (w wn : Nat) :
    ∀ (fuel k : Nat), w - k ≤ fuel → ((padRuns off w wn fuel k).map (·.2)).sum = w - k
  | 0, k, h => by simp [padRuns]; omega
  | fuel + 1, k, h => by
    simp only [padRuns]
    split
    · split
      · rename_i hk hi
        simp only [List.map_cons, List.sum_cons]
        have hl : 0 < (if off + k < 0 then min (w - k) (-(off + k)).toNat else w - k) := by
          split <;> omega
        have hl2 : (if off + k < 0 then min (w - k) (-(off + k)).toNat else w - k) ≤ w - k := by
          split <;> omega
        rw [padRuns_sum off w wn fuel _ (by omega)]
        omega
      · rename_i hk hi
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hi
        simp only [List.map_cons, List.sum_cons]
        rw [padRuns_sum off w wn fuel _ (by omega)]
        omega
    · simp; omega

/-- The runs of `extractPad` that take bits of the vector stay inside it. -/
theorem padRuns_inside (off : Int) (w wn : Nat) :
    ∀ (fuel k i len : Nat), (some i, len) ∈ padRuns off w wn fuel k → i + len ≤ wn
  | 0, _, _, _, h => by simp [padRuns] at h
  | fuel + 1, k, i, len, h => by
    simp only [padRuns] at h
    split at h
    · split at h
      · simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or] at h
        exact padRuns_inside off w wn fuel _ i len h
      · rename_i hk hi
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hi
        simp only [List.mem_cons, Prod.mk.injEq, Option.some.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · omega
        · exact padRuns_inside off w wn fuel _ i len h
    · simp at h

/-- `extractPad` with a positive width succeeds, with that width. -/
theorem extractPad_builds (n : Nat) (off : Int) (w : Nat) (s : SynSt) (hw : 0 < w) :
    Builds (extractPad n off w) s w := by
  have hw0 : (w == 0) = false := by simp; omega
  by_cases hin : (off ≥ 0 && off.toNat + w ≤ s.net.width n) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨i, s', e, x, wi⟩ := mk_builds (.extract n off.toNat) w s
      (checkOp_extract _ _ _ _ hw hin.2)
    refine ⟨i, s', ?_, x, wi⟩
    unfold extractPad wOf; sm_simp
    simp only [hw0, Bool.false_eq_true, ite_false, hin, decide_true, Bool.and_self, ite_true]
    exact e
  · let runs := padRuns off w (s.net.width n) (w + 1) 0
    let segs : List Seg := runs.map fun (src, len) => (src.map (n, ·), len)
    have hok : SegsOk s.net segs := by
      intro seg hm
      simp only [segs, List.mem_map] at hm
      obtain ⟨⟨src, len⟩, hr, rfl⟩ := hm
      refine ⟨padRuns_pos off w _ _ _ _ hr, fun a lo h => ?_⟩
      cases src with
      | none => simp at h
      | some i =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact padRuns_inside off w _ _ _ _ _ hr
    obtain ⟨is, s1, e1, x1, w1⟩ := buildSegs_ok segs s hok
    have hsum : (is.reverse.map s1.net.width).sum = w := by
      rw [List.map_reverse, List.sum_reverse, w1]
      simp only [segs, List.map_map]
      have := padRuns_sum off w (s.net.width n) (w + 1) 0 (by omega)
      simpa [Function.comp_def] using this
    obtain ⟨i, s2, e2, x2, w2⟩ := concatN_builds is.reverse s1
    refine ⟨i, s2, ?_, x1.trans x2, by rw [w2, hsum]; simp; omega⟩
    unfold extractPad wOf; sm_simp
    simp only [hw0, Bool.false_eq_true, ite_false]
    simp only [Bool.not_eq_true] at hin
    simp only [hin, Bool.false_eq_true, ite_false]
    show (do let parts ← buildSegs segs; concatN parts.reverse) s = _
    sm_simp; rw [e1]; exact e2

/-! ## Streaming concatenations -/

theorem sliceRuns_pos (total k : Nat) (hk : 0 < k) :
    ∀ (fuel pos : Nat), ∀ r ∈ sliceRuns total k fuel pos, 0 < r.2
  | 0, _, r, h => by simp [sliceRuns] at h
  | fuel + 1, pos, r, h => by
    simp only [sliceRuns] at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp only; omega
      · exact sliceRuns_pos total k hk fuel _ r h
    · simp at h

/-- The slices of a streaming concatenation have `total` bits in all. -/
theorem sliceRuns_sum (total k : Nat) (hk : 0 < k) :
    ∀ (fuel pos : Nat), total - pos ≤ fuel → ((sliceRuns total k fuel pos).map (·.2)).sum = total - pos
  | 0, pos, h => by simp [sliceRuns]; omega
  | fuel + 1, pos, h => by
    simp only [sliceRuns]
    split
    · simp only [List.map_cons, List.sum_cons]
      rw [sliceRuns_sum total k hk fuel _ (by omega)]
      omega
    · simp; omega

/-- The slices of a streaming concatenation stay inside the vector. -/
theorem sliceRuns_inside (total k : Nat) :
    ∀ (fuel pos lo len : Nat), (lo, len) ∈ sliceRuns total k fuel pos → lo + len ≤ total
  | 0, _, _, _, h => by simp [sliceRuns] at h
  | fuel + 1, pos, lo, len, h => by
    simp only [sliceRuns] at h
    split at h
    · simp only [List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · omega
      · exact sliceRuns_inside total k fuel _ lo len h
    · simp at h

/-- The value of a streaming concatenation of a vector with at least one
bit has the width `tw` of its type, and the width checks pass. -/
theorem streamValue_builds (bits : Nat) (left : Bool) (k tw : Nat) (s : SynSt) (htw : 0 < tw)
    (hb : 0 < s.net.width bits) : Builds (streamValue bits left k tw) s tw := by
  let total := s.net.width bits
  -- the slices: a node of width `total`
  have hsl : Builds (streamValue.reorder bits left k total) s total := by
    unfold streamValue.reorder
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      let segs : List Seg := (sliceRuns total k (total + 1) 0).map fun (lo, len) => (some (bits, lo), len)
      have hok : SegsOk s.net segs := by
        intro seg hm
        simp only [segs, List.mem_map] at hm
        obtain ⟨⟨lo, len⟩, hr, rfl⟩ := hm
        refine ⟨sliceRuns_pos total k hc.2 _ _ _ hr, fun a l h => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact sliceRuns_inside total k _ _ _ _ hr
      obtain ⟨is, s1, e1, x1, w1⟩ := buildSegs_ok segs s hok
      have hsum : (is.reverse.map s1.net.width).sum = total := by
        rw [List.map_reverse, List.sum_reverse, w1]
        simp only [segs, List.map_map]
        have := sliceRuns_sum total k hc.2 (total + 1) 0 (by omega)
        simpa [Function.comp_def] using this
      obtain ⟨i, s2, e2, x2, w2⟩ := concatN_builds is.reverse s1
      refine ⟨i, s2, ?_, x1.trans x2, by rw [w2, hsum]; simp [total]; omega⟩
      show (do let parts ← buildSegs segs; concatN parts.reverse) s = _
      sm_simp; rw [e1]; exact e2
    · exact ⟨bits, s, rfl, Net.Ext.refl _, rfl⟩
  obtain ⟨b, s1, e1, x1, w1⟩ := hsl
  have hb1 : 0 < s1.net.width b := by rw [w1]; exact hb
  have hrest : Builds (streamValue.fitWidth tw b total) s1 tw := by
    unfold streamValue.fitWidth
    by_cases h1 : total < tw
    · obtain ⟨z, s2, e2, x2, w2⟩ := zero_builds (tw - total) s1
      obtain ⟨i, s3, e3, x3, w3⟩ := concatN_builds [b, z] s2
      refine ⟨i, s3, ?_, x2.trans x3, ?_⟩
      · simp only [h1, ite_true]; sm_simp; rw [e2]; exact e3
      · have hb2 : s2.net.width b = total := by rw [x2.width_of_pos hb1, w1]
        have hz : s3.net.width i = s2.net.width b + s2.net.width z := by
          rw [w3]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          split <;> omega
        rw [hz, hb2, w2]; omega
    · by_cases h2 : total > tw
      · obtain ⟨i, s2, e2, x2, w2⟩ := mk_builds (.extract b (total - tw)) tw s1
          (checkOp_extract _ _ _ _ htw (by rw [w1]; omega))
        exact ⟨i, s2, by simp only [h1, h2, ite_true, ite_false]; exact e2, x2, w2⟩
      · exact ⟨b, s1, by simp only [h1, h2, ite_false]; rfl, Net.Ext.refl _, by rw [w1]; omega⟩
  obtain ⟨i, s2, e2, x2, w2⟩ := hrest
  refine ⟨i, s2, ?_, x1.trans x2, w2⟩
  unfold streamValue
  simp only [bind, StateT.bind, wOf_ok, Except.bind]
  rw [e1]; exact e2

/-! ## Assignment patterns of packed structures and unions -/

theorem mapM_wOf (l : List Nat) (s : SynSt) :
    l.mapM wOf s = .ok (l.map s.net.width, s) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, List.map_cons, bind, StateT.bind, wOf_ok, Except.bind, ih]
    rfl

theorem getD_map_width (vals : Array Nat) (f : Nat → Nat) (j : Nat) (h : j < vals.size) :
    (vals.toList.map f).getD j 0 = f (vals.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]

/-- The concatenation of the pieces of an assignment pattern of a packed
structure or union (`packPieces`) has the width `packedTotal` of the
members (the width of the type, `Ty.width_struct`, for members of their
widths), and its nodes pass the width checks. -/
theorem packConcat_builds (isStruct : Bool) (vals : Array Nat) (ord : List Nat) (s : SynSt) :
    Builds (packConcat isStruct vals ord) s
      (if packedTotal isStruct (vals.toList.map s.net.width) = 0 then 1
       else packedTotal isStruct (vals.toList.map s.net.width)) := by
  let ws := vals.toList.map s.net.width
  let seg (p : Piece) : Seg := match p.src with
    | some j => (some (vals.getD j 0, p.lo), p.width)
    | none => (none, p.width)
  let segs := (patternPieces isStruct ws ord).map seg
  have hok : SegsOk s.net segs := by
    intro sg hm
    simp only [segs, List.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    have hpos := patternPieces_pos isStruct ws ord p hp
    have ⟨hsrc, _⟩ := patternPieces_src isStruct ws ord p hp
    simp only [seg]
    split
    · rename_i j hj
      refine ⟨hpos, fun a lo h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ⟨hl, hle⟩ := hsrc j hj
      have hl' : j < vals.size := by simpa [ws] using hl
      rw [← getD_map_width vals s.net.width j hl']
      exact hle
    · exact ⟨hpos, fun a lo h => by simp at h⟩
  obtain ⟨is, s1, e1, x1, w1⟩ := buildSegs_ok segs s hok
  have hsum : (is.map s1.net.width).sum = packedTotal isStruct ws := by
    rw [w1]
    simp only [segs, List.map_map]
    have := patternPieces_width isStruct ws ord
    have e : (fun x => x.2) ∘ seg = (·.width) := by
      funext p; simp only [Function.comp_def, seg]; split <;> rfl
    rw [e]; exact this
  obtain ⟨i, s2, e2, x2, w2⟩ := concatN_builds is s1
  refine ⟨i, s2, ?_, x1.trans x2, by rw [w2, hsum]⟩
  unfold packConcat; sm_simp
  rw [mapM_wOf]
  show (do let parts ← buildSegs segs; concatN parts) s = _
  sm_simp; rw [e1]; exact e2

/-- The value of an assignment pattern of a packed structure or union has
the width of the type: `packPieces` succeeds with a node of width `w`. -/
theorem packPieces_builds (isStruct : Bool) (vals : Array Nat) (ord : List Nat) (w : Nat)
    (s : SynSt) (hw : 0 < w) : Builds (packPieces isStruct vals ord w) s w := by
  obtain ⟨i, s1, e1, x1, _⟩ := packConcat_builds isStruct vals ord s
  obtain ⟨j, s2, e2, x2, w2⟩ := resize_builds i w false s1 hw
  refine ⟨j, s2, ?_, x1.trans x2, w2⟩
  unfold packPieces; sm_simp; rw [e1]; exact e2

end SV.Synth
