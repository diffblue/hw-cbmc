/-
Module: Proofs — language inclusion by Ramsey-based certificates

`check_sound`: when `Ramsey.check A B nf mem C` holds, for a normalisation
`nf` that keeps the triples of a graph and a membership test `mem` that
answers `true` only for arcs of `C`, every word accepted by `A` is
accepted by `B`.  `inclRamsey_sound` instantiates it for the compiled
test, `checkKernel_sound` for the kernel version.

Along a word, the letter classes (`coverOk`) give the numbers of the
graphs of its segments, by the successor table (`graphsOk`), and an
accepting run of `A` gives arcs whose graph numbers are these
(`uniformOk` makes the edges of the run edges of their classes); all of
them are in the certificate (`closedOk`).  Ramsey's theorem
(`Proof/Ramsey.lean`) gives positions `f 0 < f 1 < …` such that all
segments between them have the same arc `x`.  `x` is a loop arc: it
starts and ends in the same state, it has all the sets of `A` (the run
visits each between some pair of positions), and its graph is idempotent,
since the graph of a concatenation has the triples of the composition of
the graphs (`seg_compose`).  With the prefix arc up to `f 0`, `lassoOk`
gives a path of `B` from its start state to a state `q` on the word up to
`f 1` and a triple `(q, q, all sets)` in the graph of `x`, i.e. a path
from `q` to `q` visiting every set of `B` on every segment; `glue` joins
them into an accepting run.
-/

import Ltl2tgba.Impl.RamseyCert
import Ltl2tgba.Proof.Cert
import Ltl2tgba.Proof.Ramsey
import Std.Data.HashSet.Lemmas

namespace Ltl2tgba
namespace Ramsey

/-! ## Sets, labels and tables -/

theorem mem_norm {n : Nat} {l : List Nat} {j : Nat} : j ∈ norm n l ↔ j < n ∧ j ∈ l := by
  simp [norm, List.mem_filter, List.mem_range]

theorem norm_congr {n : Nat} {l l' : List Nat} (h : ∀ j, j < n → (j ∈ l ↔ j ∈ l')) :
    norm n l = norm n l' := by
  unfold norm
  apply List.filter_congr
  intro j hj
  have := h j (List.mem_range.mp hj)
  rw [Bool.eq_iff_iff]
  simpa using this

theorem norm_range {n : Nat} {l : List Nat} (h : ∀ j, j < n → j ∈ l) : norm n l = List.range n :=
  List.filter_eq_self.mpr fun j hj => by simpa using h j (List.mem_range.mp hj)

theorem out_eq_nil (A : GAut) {q : Nat} (hq : ¬ q < A.numStates) : A.out q = [] := by
  unfold GAut.out Array.getD
  simp only [GAut.numStates] at hq
  simp [hq]

theorem lt_of_mem_out (A : GAut) {q : Nat} {e : IEdge} (h : e ∈ A.out q) : q < A.numStates := by
  apply Classical.byContradiction
  intro hq
  rw [out_eq_nil A hq] at h
  exact absurd h List.not_mem_nil

theorem eval_neg (x : Nat → Bool) : ∀ f : Bdd, (neg f).eval x = !(f.eval x)
  | .tt => rfl
  | .ff => rfl
  | .node v lo hi => by
      simp only [neg, Bdd.eval, eval_neg x lo, eval_neg x hi]
      split <;> rfl

theorem enabled_eval {c lab : Bdd} {x : Nat → Bool} (h : enabled c lab = true)
    (hc : c.eval x = true) : lab.eval x = true :=
  Cert.implies_spec x lab c [] h (Cert.consistent_nil x) hc

theorem misses_eval {c lab : Bdd} {x : Nat → Bool} (h : misses c lab = true)
    (hc : c.eval x = true) : lab.eval x = false := by
  have := Cert.implies_spec x (neg lab) c [] h (Cert.consistent_nil x) hc
  rw [eval_neg] at this
  simpa using this

theorem cover_spec {cls : List Bdd} (h : coverOk cls = true) (x : Nat → Bool) :
    ∃ (i : Nat) (c : Bdd), cls[i]? = some c ∧ c.eval x = true := by
  have hv := Cert.valid_spec x _ [] h (Cert.consistent_nil x)
  have key : ∀ l : List Bdd, (l.foldr Cert.bor .ff).eval x = true →
      ∃ (i : Nat) (c : Bdd), l[i]? = some c ∧ c.eval x = true := by
    intro l
    induction l with
    | nil => intro h; simp [Bdd.eval] at h
    | cons d ds ih =>
        intro h
        rw [List.foldr_cons, Cert.eval_bor, Bool.or_eq_true] at h
        rcases h with h | h
        · exact ⟨0, d, rfl, h⟩
        · obtain ⟨i, c, hi, hc⟩ := ih h
          exact ⟨i + 1, c, by simpa using hi, hc⟩
  exact key cls hv

theorem mem_outOn {B : GAut} {c : Bdd} {q : Nat} {e : IEdge} :
    e ∈ outOn B c q ↔ e ∈ B.out q ∧ enabled c e.label = true := by
  simp [outOn, List.mem_filter, Cert.outL_eq]

theorem outOn_nil (B : GAut) (c : Bdd) {q : Nat} (hq : ¬ q < B.numStates) : outOn B c q = [] := by
  simp [outOn, Cert.outL_eq, out_eq_nil B hq]

theorem getD_tab (n : Nat) (f : Nat → List IEdge) (hf : ∀ q, ¬ q < n → f q = []) (q : Nat) :
    ((List.range n).toArray.map f).getD q [] = f q := by
  by_cases hq : q < n
  · simp [Array.getD_eq_getD_getElem?, hq]
  · simp [Array.getD_eq_getD_getElem?, hq, hf q hq]

/-- The tables of class `c`. -/
theorem tables_mem {A B : GAut} {cls : List Bdd} {t : Array (List IEdge) × Array (List IEdge)}
    {i : Nat} (h : (t, i) ∈ (tables A B cls).zipIdx) :
    ∃ c, cls[i]? = some c ∧ (∀ q, t.1.getD q [] = outOn A c q) ∧
      ∀ q, t.2.getD q [] = outOn B c q := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  simp only [tables, List.getElem?_map] at h
  cases hc : cls[i]? with
  | none => rw [hc] at h; cases h
  | some c =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨c, rfl, getD_tab _ _ (fun _ hq => outOn_nil A c hq),
        getD_tab _ _ (fun _ hq => outOn_nil B c hq)⟩

theorem tables_get {A B : GAut} {cls : List Bdd} {i : Nat} {c : Bdd} (h : cls[i]? = some c) :
    (((List.range A.numStates).toArray.map (outOn A c),
      (List.range B.numStates).toArray.map (outOn B c)), i) ∈ (tables A B cls).zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?]
  simp [tables, List.getElem?_map, h]

/-! ## Graphs -/

theorem mem_dedupAdj : ∀ (l : Graph) (t : Triple), t ∈ dedupAdj l ↔ t ∈ l
  | [], _ => by simp [dedupAdj]
  | [x], _ => by simp [dedupAdj]
  | x :: y :: l, t => by
      unfold dedupAdj
      split
      · rename_i h
        subst h
        rw [mem_dedupAdj (x :: l) t]
        simp
      · rw [List.mem_cons, mem_dedupAdj (y :: l) t]
        simp

theorem mem_ins (x : Triple) : ∀ (g : Graph) (t : Triple), t ∈ ins x g ↔ t = x ∨ t ∈ g
  | [], _ => by simp [ins]
  | y :: ys, t => by
      unfold ins
      split
      · rename_i h
        subst h
        simp
      · split
        · simp
        · rw [List.mem_cons, mem_ins x ys t, List.mem_cons]
          constructor
          · rintro (h | h | h) <;> simp_all
          · rintro (h | h | h) <;> simp_all

theorem mem_insAll : ∀ (l : List Triple) (t : Triple), t ∈ insAll l ↔ t ∈ l
  | [], _ => by simp [insAll]
  | x :: l, t => by
      unfold insAll
      rw [List.foldr_cons, mem_ins, List.mem_cons]
      exact or_congr Iff.rfl (mem_insAll l t)

theorem mem_stepG (B : GAut) {nf : List Triple → Graph} (hnf : ∀ l t, t ∈ nf l ↔ t ∈ l)
    (eo : Nat → List IEdge) (g : Graph) (t : Triple) :
    t ∈ stepG B nf eo g ↔ ∃ u, u ∈ g ∧ ∃ e, e ∈ eo u.2.1 ∧
      t = (u.1, e.dst, norm B.numSets (u.2.2 ++ e.marks ++ Cert.marksL B u.2.1)) := by
  unfold stepG
  rw [hnf]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, e, he, rfl⟩; exact ⟨u, hu, e, he, rfl⟩
  · rintro ⟨u, hu, e, he, rfl⟩; exact ⟨u, hu, e, he, rfl⟩

theorem mem_compose (n : Nat) {nf : List Triple → Graph} (hnf : ∀ l t, t ∈ nf l ↔ t ∈ l)
    (g h : Graph) (t : Triple) :
    t ∈ compose n nf g h ↔ ∃ u, u ∈ g ∧ ∃ v, v ∈ h ∧ v.1 = u.2.1 ∧
      t = (u.1, v.2.1, norm n (u.2.2 ++ v.2.2)) := by
  unfold compose
  rw [hnf]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, he⟩, rfl⟩; exact ⟨u, hu, v, hv, he, rfl⟩
  · rintro ⟨u, hu, v, hv, he, rfl⟩; exact ⟨u, hu, v, ⟨hv, he⟩, rfl⟩

/-- Two graphs have the same triples. -/
def Same (g h : Graph) : Prop := ∀ t, t ∈ g ↔ t ∈ h

theorem stepG_same (B : GAut) {nf : List Triple → Graph} (hnf : ∀ l t, t ∈ nf l ↔ t ∈ l)
    (eo : Nat → List IEdge) {g h : Graph} (hs : Same g h) :
    Same (stepG B nf eo g) (stepG B nf eo h) := by
  intro t
  rw [mem_stepG B hnf, mem_stepG B hnf]
  constructor
  · rintro ⟨u, hu, e, he, rfl⟩; exact ⟨u, (hs u).mp hu, e, he, rfl⟩
  · rintro ⟨u, hu, e, he, rfl⟩; exact ⟨u, (hs u).mpr hu, e, he, rfl⟩

/-- Appending one letter after a composition. -/
theorem compose_stepG (B : GAut) {nf : List Triple → Graph} (hnf : ∀ l t, t ∈ nf l ↔ t ∈ l)
    (eo : Nat → List IEdge) (g h : Graph) :
    Same (compose B.numSets nf g (stepG B nf eo h)) (stepG B nf eo (compose B.numSets nf g h)) := by
  intro t
  rw [mem_compose _ hnf, mem_stepG B hnf]
  constructor
  · rintro ⟨u, hu, v, hv, hvu, rfl⟩
    obtain ⟨y, hy, e, he, rfl⟩ := (mem_stepG B hnf _ _ _).mp hv
    refine ⟨(u.1, y.2.1, norm B.numSets (u.2.2 ++ y.2.2)),
      (mem_compose _ hnf _ _ _).mpr ⟨u, hu, y, hy, hvu, rfl⟩, e, he, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    apply norm_congr
    intro j hj
    simp only [List.mem_append, mem_norm, hj, true_and, or_assoc]
  · rintro ⟨u, hu, e, he, rfl⟩
    obtain ⟨x, hx, y, hy, hyx, rfl⟩ := (mem_compose _ hnf _ _ _).mp hu
    refine ⟨x, hx, (y.1, e.dst, norm B.numSets (y.2.2 ++ e.marks ++ Cert.marksL B y.2.1)),
      (mem_stepG B hnf _ _ _).mpr ⟨y, hy, e, he, rfl⟩, hyx, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    apply norm_congr
    intro j hj
    simp only [List.mem_append, mem_norm, hj, true_and, or_assoc]

/-- Composing with the graph of one letter. -/
theorem compose_one (B : GAut) {nf : List Triple → Graph} (hnf : ∀ l t, t ∈ nf l ↔ t ∈ l)
    (eo : Nat → List IEdge) (heo : ∀ q, ¬ q < B.numStates → eo q = []) (g : Graph) :
    Same (compose B.numSets nf g (stepG B nf eo (idG B))) (stepG B nf eo g) := by
  intro t
  rw [mem_compose _ hnf, mem_stepG B hnf]
  constructor
  · rintro ⟨u, hu, v, hv, hvu, rfl⟩
    obtain ⟨y, hy, e, he, rfl⟩ := (mem_stepG B hnf _ _ _).mp hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    simp only at hvu he
    subst hvu
    refine ⟨u, hu, e, he, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    apply norm_congr
    intro j hj
    simp only [List.mem_append, mem_norm, hj, true_and, List.nil_append, or_assoc]
  · rintro ⟨u, hu, e, he, rfl⟩
    have hq : u.2.1 < B.numStates := by
      apply Classical.byContradiction
      intro hq
      rw [heo _ hq] at he
      exact absurd he List.not_mem_nil
    refine ⟨u, hu, (u.2.1, e.dst, norm B.numSets ([] ++ e.marks ++ Cert.marksL B u.2.1)),
      (mem_stepG B hnf _ _ _).mpr ⟨(u.2.1, u.2.1, []),
        List.mem_map.mpr ⟨u.2.1, List.mem_range.mpr hq, rfl⟩, e, he, rfl⟩, rfl, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    apply norm_congr
    intro j hj
    simp only [List.mem_append, mem_norm, hj, true_and, List.nil_append, or_assoc]

/-! ## Paths of `B` -/

/-- `B` has a path on `w` from `q` at position `a` to `q'` at position `b`
that visits the sets of `F` below `B.numSets`. -/
def BPath (B : GAut) (w : IWord) (a b q q' : Nat) (F : List Nat) : Prop :=
  ∃ (st : Nat → Nat) (ed : Nat → IEdge), st a = q ∧ st b = q' ∧
    (∀ m, a ≤ m → m < b → ed m ∈ B.out (st m) ∧ (ed m).dst = st (m + 1) ∧
      (ed m).label.eval (w m) = true) ∧
    ∀ j, j ∈ F → j < B.numSets → ∃ m, a ≤ m ∧ m < b ∧ (j ∈ (ed m).marks ∨ j ∈ B.marksOf (st m))

theorem bpath_nil (B : GAut) (w : IWord) (a q : Nat) : BPath B w a a q q [] :=
  ⟨fun _ => q, fun _ => default, rfl, rfl, fun _ h1 h2 => absurd h2 (by omega),
    fun _ hj => absurd hj List.not_mem_nil⟩

theorem bpath_snoc {B : GAut} {w : IWord} {a b q q1 : Nat} {F : List Nat}
    (hp : BPath B w a b q q1 F) (hab : a ≤ b) (e : IEdge) (he : e ∈ B.out q1)
    (hv : e.label.eval (w b) = true) :
    BPath B w a (b + 1) q e.dst (norm B.numSets (F ++ e.marks ++ Cert.marksL B q1)) := by
  obtain ⟨st, ed, h0, h1, hs, hF⟩ := hp
  refine ⟨fun m => if m ≤ b then st m else e.dst, fun m => if m < b then ed m else e,
    ?_, ?_, ?_, ?_⟩
  · simp only [hab, ite_true, h0]
  · simp only [show ¬ b + 1 ≤ b by omega, ite_false]
  · intro m hm1 hm2
    by_cases hmb : m < b
    · obtain ⟨x1, x2, x3⟩ := hs m hm1 hmb
      simp only [hmb, ite_true, Nat.le_of_lt hmb, show m + 1 ≤ b by omega]
      exact ⟨x1, x2, x3⟩
    · have hm : m = b := by omega
      subst hm
      simp only [Nat.lt_irrefl, ite_false, Nat.le_refl, ite_true, show ¬ m + 1 ≤ m by omega]
      refine ⟨by simpa [h1] using he, ?_, hv⟩
      simp
  · intro j hj hjn
    rw [mem_norm] at hj
    simp only [List.mem_append] at hj
    rcases hj.2 with (h | h) | h
    · obtain ⟨m, hm1, hm2, hm⟩ := hF j h hjn
      refine ⟨m, hm1, by omega, ?_⟩
      simp only [hm2, ite_true, Nat.le_of_lt hm2]
      exact hm
    · refine ⟨b, hab, by omega, ?_⟩
      simp only [Nat.lt_irrefl, ite_false, Nat.le_refl, ite_true]
      exact Or.inl h
    · refine ⟨b, hab, by omega, ?_⟩
      simp only [Nat.lt_irrefl, ite_false, Nat.le_refl, ite_true, h1]
      rw [Cert.marksL_eq] at h
      exact Or.inr h

/-- Paths that follow each other between increasing positions form an
accepting run when every path after the first visits every set. -/
theorem glue (B : GAut) (w : IWord) (g : Nat → Nat) (hg0 : g 0 = 0) (hg : ∀ j, g j < g (j + 1))
    (q : Nat → Nat) (F : Nat → List Nat) (hq0 : q 0 = B.start)
    (hseg : ∀ j, BPath B w (g j) (g (j + 1)) (q j) (q (j + 1)) (F j))
    (hF : ∀ j k, k < B.numSets → k ∈ F (j + 1)) : B.Accepts w := by
  let st := fun j => Classical.choose (hseg j)
  let ed := fun j => Classical.choose (Classical.choose_spec (hseg j))
  have hP : ∀ j, st j (g j) = q j ∧ st j (g (j + 1)) = q (j + 1) ∧
      (∀ m, g j ≤ m → m < g (j + 1) → ed j m ∈ B.out (st j m) ∧ (ed j m).dst = st j (m + 1) ∧
        (ed j m).label.eval (w m) = true) ∧
      ∀ k, k ∈ F j → k < B.numSets → ∃ m, g j ≤ m ∧ m < g (j + 1) ∧
        (k ∈ (ed j m).marks ∨ k ∈ B.marksOf (st j m)) :=
    fun j => Classical.choose_spec (Classical.choose_spec (hseg j))
  have mono := lt_of_strict hg
  have hge : ∀ j, j ≤ g j := fun j => by have := le_of_strict hg j; omega
  have hex : ∀ m, ∃ j, m < g (j + 1) := fun m => ⟨m, by have := hge (m + 1); omega⟩
  let idx := fun m => Classical.choose (exists_least (fun j => m < g (j + 1)) _
    (Classical.choose_spec (hex m)))
  have hidx : ∀ m, m < g (idx m + 1) ∧ ∀ k, k < idx m → ¬ m < g (k + 1) := fun m =>
    Classical.choose_spec (exists_least (fun j => m < g (j + 1)) _ (Classical.choose_spec (hex m)))
  have idx_eq : ∀ m j, g j ≤ m → m < g (j + 1) → idx m = j := by
    intro m j h1 h2
    obtain ⟨hlt, hleast⟩ := hidx m
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : g (idx m + 1) ≤ g j := by
        rcases Nat.lt_or_ge (idx m + 1) j with h' | h'
        · exact Nat.le_of_lt (mono _ _ h')
        · have : idx m + 1 = j := by omega
          rw [this]; exact Nat.le_refl _
      omega
    · exact hleast j h h2
  let Q := fun m => st (idx m) m
  let E := fun m => ed (idx m) m
  have hlo : ∀ m, g (idx m) ≤ m := by
    intro m
    obtain ⟨_, hleast⟩ := hidx m
    rcases Nat.eq_zero_or_pos (idx m) with h | h
    · rw [h, hg0]; exact Nat.zero_le _
    · have := hleast (idx m - 1) (by omega)
      rw [show idx m - 1 + 1 = idx m by omega] at this
      omega
  refine ⟨Q, E, ⟨?_, fun m => ?_⟩, fun k hk n => ?_⟩
  · have h0 : idx 0 = 0 :=
      idx_eq 0 0 (by omega) (by have := hg 0; simp only [hg0] at this; exact this)
    show st (idx 0) 0 = B.start
    rw [h0, ← hq0, ← (hP 0).1, hg0]
  · have hm1 := hlo m
    have hm2 := (hidx m).1
    obtain ⟨x1, x2, x3⟩ := (hP (idx m)).2.2.1 m hm1 hm2
    refine ⟨x1, ?_, x3⟩
    show (ed (idx m) m).dst = st (idx (m + 1)) (m + 1)
    rw [x2]
    by_cases hc : m + 1 < g (idx m + 1)
    · rw [idx_eq (m + 1) (idx m) (by omega) hc]
    · have he : m + 1 = g (idx m + 1) := by omega
      rw [idx_eq (m + 1) (idx m + 1) (by omega) (by rw [he]; exact hg _), he,
        (hP (idx m)).2.1, (hP (idx m + 1)).1]
  · obtain ⟨m, hm1, hm2, hm⟩ := (hP (n + 1)).2.2.2 k (hF n k hk) hk
    refine ⟨m, by have := hge (n + 1); omega, ?_⟩
    show k ∈ (ed (idx m) m).marks ∨ k ∈ B.marksOf (st (idx m) m)
    rw [idx_eq m (n + 1) hm1 hm2]
    exact hm

/-! ## The arcs of a run -/

/-- The number of the graph of the segment of length `k` from position
`i`, for the classes `ci` of the letters. -/
def sg (C : RamseyCert) (ci : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => nx C (sg C ci i k) (ci (i + k))

/-- The sets that the run `qa`, `ea` of `A` visits on the segment of
length `k` from position `i`. -/
def Fa (A : GAut) (qa : Nat → Nat) (ea : Nat → IEdge) (i : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => norm A.numSets (Fa A qa ea i k ++ (ea (i + k)).marks ++ Cert.marksL A (qa (i + k)))

/-- The arc of the segment of length `k` from position `i`. -/
def arcAt (A : GAut) (C : RamseyCert) (ci qa : Nat → Nat) (ea : Nat → IEdge) (i k : Nat) : Arc :=
  ⟨qa i, qa (i + k), Fa A qa ea i k, sg C ci i k⟩

theorem graphs_spec {B : GAut} {nf : List Triple → Graph} {C : RamseyCert} {T : Tables}
    (hT : T = tables A B C.letters) (h : graphsOk B nf C T = true) :
    0 < C.graphs.size ∧ gr C 0 = idG B ∧
      ∀ i ci c, i < C.graphs.size → C.letters[ci]? = some c → nx C i ci < C.graphs.size →
        gr C (nx C i ci) = stepG B nf (outOn B c) (gr C i) := by
  unfold graphsOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨h0, hid⟩, hall⟩ := h
  refine ⟨h0, hid, fun i ci c hi hc hn => ?_⟩
  have := hall i (List.mem_range.mpr hi) _ (hT ▸ tables_get (A := A) (B := B) hc)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
  rcases this with h | h
  · exact absurd hn h
  · rw [← h]
    congr 1
    funext q
    exact getD_tab _ _ (fun _ hq => outOn_nil B c hq) q

section run

variable {A B : GAut} {nf : List Triple → Graph} {mem : Arc → Bool} {C : RamseyCert}
  {w : IWord} {qa : Nat → Nat} {ea : Nat → IEdge} {ci : Nat → Nat}

theorem arcAt_succ (hrun : A.IsRun w qa ea) (i k : Nat) :
    arcAt A C ci qa ea i (k + 1) = arcStep A C (arcAt A C ci qa ea i k) (ea (i + k)) (ci (i + k)) := by
  simp only [arcAt, arcStep, Fa, sg, (hrun.2 (i + k)).2.1]
  rfl

theorem succ_mem (hU : uniformOk A C.letters = true) (hrun : A.IsRun w qa ea)
    (hci : ∀ i, ∃ c, C.letters[ci i]? = some c ∧ c.eval (w i) = true)
    (x : Arc) (m : Nat) (hx : x.p' = qa m) :
    arcStep A C x (ea m) (ci m) ∈ succs A C (tables A B C.letters) x := by
  obtain ⟨c, hc, hcv⟩ := hci m
  unfold succs
  rw [List.mem_flatMap]
  refine ⟨_, tables_get (A := A) (B := B) hc, ?_⟩
  rw [List.mem_map]
  refine ⟨ea m, ?_, rfl⟩
  rw [getD_tab _ _ (fun _ hq => outOn_nil A c hq), hx, mem_outOn]
  have he := (hrun.2 m).1
  refine ⟨he, ?_⟩
  have hq := lt_of_mem_out A he
  unfold uniformOk at hU
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hU c
    (List.mem_of_getElem? hc)) (qa m) (List.mem_range.mpr hq)) (ea m) (by rw [Cert.outL_eq]; exact he)
  rcases Bool.or_eq_true _ _ |>.mp this with h | h
  · exact h
  · have := misses_eval h hcv
    rw [(hrun.2 m).2.2] at this
    cases this

theorem arc_in (hC : closedOk A mem C (tables A B C.letters) = true)
    (hmem : ∀ x, mem x = true → x ∈ C.arcs) (hU : uniformOk A C.letters = true)
    (hrun : A.IsRun w qa ea) (hci : ∀ i, ∃ c, C.letters[ci i]? = some c ∧ c.eval (w i) = true)
    (i : Nat) : ∀ k, arcAt A C ci qa ea i (k + 1) ∈ C.arcs ∧ sg C ci i (k + 1) < C.graphs.size := by
  unfold closedOk at hC
  simp only [Bool.and_eq_true, List.all_eq_true] at hC
  obtain ⟨hstart, hstep⟩ := hC
  have hin : ∀ y, inSet mem C y = true → y ∈ C.arcs ∧ y.g < C.graphs.size := by
    intro y hy
    simp only [inSet, Bool.and_eq_true, decide_eq_true_eq] at hy
    exact ⟨hmem y hy.1, hy.2⟩
  intro k
  induction k with
  | zero =>
      rw [arcAt_succ hrun]
      have hq := lt_of_mem_out A (hrun.2 i).1
      exact hin _ (hstart (qa i) (List.mem_range.mpr hq) _
        (succ_mem (B := B) hU hrun hci (startArc (qa i)) i rfl))
  | succ k ih =>
      rw [arcAt_succ hrun]
      exact hin _ (hstep _ ih.1 _ (succ_mem (B := B) hU hrun hci _ (i + (k + 1)) rfl))

theorem sg_lt (hG : graphsOk B nf C (tables A B C.letters) = true)
    (hC : closedOk A mem C (tables A B C.letters) = true)
    (hmem : ∀ x, mem x = true → x ∈ C.arcs) (hU : uniformOk A C.letters = true)
    (hrun : A.IsRun w qa ea) (hci : ∀ i, ∃ c, C.letters[ci i]? = some c ∧ c.eval (w i) = true)
    (i : Nat) : ∀ k, sg C ci i k < C.graphs.size
  | 0 => (graphs_spec rfl hG).1
  | k + 1 => (arc_in hC hmem hU hrun hci i k).2

theorem gr_succ (hG : graphsOk B nf C (tables A B C.letters) = true)
    (hC : closedOk A mem C (tables A B C.letters) = true)
    (hmem : ∀ x, mem x = true → x ∈ C.arcs) (hU : uniformOk A C.letters = true)
    (hrun : A.IsRun w qa ea) (hci : ∀ i, ∃ c, C.letters[ci i]? = some c ∧ c.eval (w i) = true)
    (i k : Nat) : ∃ c, C.letters[ci (i + k)]? = some c ∧ c.eval (w (i + k)) = true ∧
      gr C (sg C ci i (k + 1)) = stepG B nf (outOn B c) (gr C (sg C ci i k)) := by
  obtain ⟨c, hc, hcv⟩ := hci (i + k)
  exact ⟨c, hc, hcv, (graphs_spec rfl hG).2.2 _ _ c (sg_lt hG hC hmem hU hrun hci i k) hc
    (sg_lt hG hC hmem hU hrun hci i (k + 1))⟩

theorem seg_path (hnf : ∀ l t, t ∈ nf l ↔ t ∈ l)
    (hG : graphsOk B nf C (tables A B C.letters) = true)
    (hC : closedOk A mem C (tables A B C.letters) = true)
    (hmem : ∀ x, mem x = true → x ∈ C.arcs) (hU : uniformOk A C.letters = true)
    (hrun : A.IsRun w qa ea) (hci : ∀ i, ∃ c, C.letters[ci i]? = some c ∧ c.eval (w i) = true)
    (i : Nat) : ∀ k t, t ∈ gr C (sg C ci i k) → BPath B w i (i + k) t.1 t.2.1 t.2.2
  | 0, t, ht => by
      simp only [sg, (graphs_spec rfl hG).2.1, idG, List.mem_map, List.mem_range] at ht
      obtain ⟨q, -, rfl⟩ := ht
      exact bpath_nil B w i q
  | k + 1, t, ht => by
      obtain ⟨c, -, hcv, he⟩ := gr_succ hG hC hmem hU hrun hci i k
      rw [he, mem_stepG B hnf] at ht
      obtain ⟨u, hu, e, he', rfl⟩ := ht
      rw [mem_outOn] at he'
      exact bpath_snoc (seg_path hnf hG hC hmem hU hrun hci i k u hu) (by omega) e he'.1
        (enabled_eval he'.2 hcv)

theorem seg_compose (hnf : ∀ l t, t ∈ nf l ↔ t ∈ l)
    (hG : graphsOk B nf C (tables A B C.letters) = true)
    (hC : closedOk A mem C (tables A B C.letters) = true)
    (hmem : ∀ x, mem x = true → x ∈ C.arcs) (hU : uniformOk A C.letters = true)
    (hrun : A.IsRun w qa ea) (hci : ∀ i, ∃ c, C.letters[ci i]? = some c ∧ c.eval (w i) = true)
    (i k : Nat) : ∀ m, Same (gr C (sg C ci i (k + (m + 1))))
      (compose B.numSets nf (gr C (sg C ci i k)) (gr C (sg C ci (i + k) (m + 1))))
  | 0 => by
      obtain ⟨c, hc, -, he⟩ := gr_succ hG hC hmem hU hrun hci i k
      obtain ⟨c', hc', -, he'⟩ := gr_succ hG hC hmem hU hrun hci (i + k) 0
      have : c' = c := by
        rw [Nat.add_zero] at hc'
        rw [hc] at hc'
        exact (Option.some.inj hc').symm
      subst this
      rw [he, he']
      simp only [sg, (graphs_spec rfl hG).2.1]
      intro t
      exact ((compose_one B hnf _ (fun _ hq => outOn_nil B c' hq) _) t).symm
  | m + 1 => by
      have ih := seg_compose hnf hG hC hmem hU hrun hci i k m
      obtain ⟨c, hc, -, he⟩ := gr_succ hG hC hmem hU hrun hci i (k + (m + 1))
      obtain ⟨c', hc', -, he'⟩ := gr_succ hG hC hmem hU hrun hci (i + k) (m + 1)
      have : c' = c := by
        rw [show i + k + (m + 1) = i + (k + (m + 1)) by omega] at hc'
        rw [hc] at hc'
        exact (Option.some.inj hc').symm
      subst this
      show Same (gr C (sg C ci i (k + (m + 1) + 1))) _
      rw [he, he']
      intro t
      rw [stepG_same B hnf _ ih t]
      exact ((compose_stepG B hnf _ _ _) t).symm

theorem Fa_mem (hrun : A.IsRun w qa ea) (i : Nat) : ∀ k j, j < A.numSets →
    (∃ m, i ≤ m ∧ m < i + k ∧ (j ∈ (ea m).marks ∨ j ∈ A.marksOf (qa m))) → j ∈ Fa A qa ea i k
  | 0, _, _, ⟨_, h1, h2, _⟩ => absurd h2 (by omega)
  | k + 1, j, hj, ⟨m, h1, h2, h⟩ => by
      simp only [Fa, mem_norm, List.mem_append]
      refine ⟨hj, ?_⟩
      by_cases hm : m < i + k
      · exact Or.inl (Or.inl (Fa_mem hrun i k j hj ⟨m, h1, hm, h⟩))
      · have : m = i + k := by omega
        subst this
        rw [Cert.marksL_eq]
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

end run

/-! ## Soundness -/

/-- A checked certificate proves language inclusion. -/
theorem check_sound (A B : GAut) (nf : List Triple → Graph) (mem : Arc → Bool) (C : RamseyCert)
    (hnf : ∀ l t, t ∈ nf l ↔ t ∈ l) (hmem : ∀ x, mem x = true → x ∈ C.arcs)
    (h : check A B nf mem C = true) : ∀ w, A.Accepts w → B.Accepts w := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hcov, hU⟩, hG⟩, hC⟩, hL⟩ := h
  rintro w ⟨qa, ea, hrun, hacc⟩
  have hc0 := fun i => cover_spec hcov (w i)
  let ci := fun i => Classical.choose (hc0 i)
  have hci : ∀ i, ∃ c, C.letters[ci i]? = some c ∧ c.eval (w i) = true :=
    fun i => Classical.choose_spec (hc0 i)
  have AI := arc_in hC hmem hU hrun hci
  have SC := seg_compose hnf hG hC hmem hU hrun hci
  have SP := seg_path hnf hG hC hmem hU hrun hci
  -- the colouring of pairs of positions by arcs
  let col := fun i j => arcAt A C ci qa ea i (j - i)
  have hcol : ∀ i j, i < j → col i j ∈ C.arcs := by
    intro i j hij
    show arcAt A C ci qa ea i (j - i) ∈ C.arcs
    rw [show j - i = (j - i - 1) + 1 by omega]
    exact (AI i _).1
  obtain ⟨x, f, hf, hf0, hfx⟩ := ramsey C.arcs col hcol 1
  have fmono := lt_of_strict hf
  have fge := le_of_strict hf
  have hx : ∀ j l, j < l → arcAt A C ci qa ea (f j) (f l - f j) = x := hfx
  -- the arc `x` is a loop arc
  have hx01 := hx 0 1 (by omega)
  have hx12 := hx 1 2 (by omega)
  have hx02 := hx 0 2 (by omega)
  have f01 := fmono 0 1 (by omega)
  have f12 := fmono 1 2 (by omega)
  have hxp : x.p = qa (f 0) := by rw [← hx01]; rfl
  have hxp1 : x.p = qa (f 1) := by rw [← hx12]; rfl
  have hxp' : x.p' = qa (f 1) := by
    rw [← hx01]; show qa (f 0 + (f 1 - f 0)) = qa (f 1); rw [show f 0 + (f 1 - f 0) = f 1 by omega]
  have hxg : ∀ j l, j < l → x.g = sg C ci (f j) (f l - f j) := by
    intro j l hjl; rw [← hx j l hjl]; rfl
  have hxF : x.F = List.range A.numSets := by
    have hall : ∀ j, j < A.numSets → j ∈ x.F := by
      intro j hj
      obtain ⟨m, hm, hv⟩ := hacc j hj (f 0)
      have hl := hx 0 (m + 1) (by omega)
      have := fge (m + 1)
      rw [← hl]
      exact Fa_mem hrun (f 0) _ j hj ⟨m, hm, by omega, hv⟩
    have e1 : x.F = Fa A qa ea (f 0) ((f 1 - f 0 - 1) + 1) := by
      rw [← hx01, show f 1 - f 0 = (f 1 - f 0 - 1) + 1 by omega]; rfl
    rw [e1] at hall ⊢
    simp only [Fa] at hall ⊢
    exact norm_range fun j hj => (mem_norm.mp (hall j hj)).2
  have hxlt : x.g < C.graphs.size := by
    rw [hxg 0 1 (by omega), show f 1 - f 0 = (f 1 - f 0 - 1) + 1 by omega]
    exact (AI _ _).2
  have hidem : Same (gr C x.g) (compose B.numSets nf (gr C x.g) (gr C x.g)) := by
    have := SC (f 0) (f 1 - f 0) (f 2 - f 1 - 1)
    rw [show f 1 - f 0 + (f 2 - f 1 - 1 + 1) = f 2 - f 0 by omega,
      show f 0 + (f 1 - f 0) = f 1 by omega, show f 2 - f 1 - 1 + 1 = f 2 - f 1 by omega,
      ← hxg 0 2 (by omega), ← hxg 0 1 (by omega), ← hxg 1 2 (by omega)] at this
    exact this
  -- the prefix arc up to `f 0`
  have hs : arcAt A C ci qa ea 0 (f 0) ∈ C.arcs := by
    have := (AI 0 (f 0 - 1)).1
    rwa [show f 0 - 1 + 1 = f 0 by omega] at this
  -- what `lassoOk` gives for them
  have hlasso : lassoB B (gr C (sg C ci 0 (f 0))) (toLoops B (gr C x.g)) = true := by
    unfold lassoOk at hL
    simp only [List.all_eq_true] at hL
    have hloop : x ∈ loops A C ((List.range C.graphs.size).toArray.map
        fun i => idem B.numSets nf (gr C i)) := by
      unfold loops
      rw [List.mem_filter]
      have hxin : x ∈ C.arcs := by
        rw [← hx01, show f 1 - f 0 = (f 1 - f 0 - 1) + 1 by omega]; exact (AI _ _).1
      refine ⟨hxin, ?_⟩
      · simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨hxp1.trans hxp'.symm, hxF⟩, ?_⟩
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray,
          List.getElem?_range hxlt, Option.map_some, Option.getD_some]
        unfold idem
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
        exact ⟨fun t ht => (hidem t).mpr ht, fun t ht => (hidem t).mp ht⟩
    have := hL x hloop (arcAt A C ci qa ea 0 (f 0)) (List.mem_filter.mpr ⟨hs, by
      simp only [beq_iff_eq]; exact hrun.1⟩)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this with h | h
    · exact absurd (show qa (0 + f 0) = x.p by rw [Nat.zero_add, hxp]) h
    · exact h
  unfold lassoB at hlasso
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, toLoops, List.mem_filter,
    List.contains_iff_mem] at hlasso
  obtain ⟨t, ht, ht0, u, ⟨hu, hloopu⟩, hut⟩ := hlasso
  -- a path of `B` from its start to `u.2.1` on the word up to `f 1`
  have hpre : BPath B w 0 (f 1) B.start u.2.1 (norm B.numSets (t.2.2 ++ u.2.2)) := by
    have hc := SC 0 (f 0) (f 1 - f 0 - 1)
    rw [show f 0 + (f 1 - f 0 - 1 + 1) = f 1 by omega, Nat.zero_add,
      show f 1 - f 0 - 1 + 1 = f 1 - f 0 by omega, ← hxg 0 1 (by omega)] at hc
    have hm := (hc (t.1, u.2.1, norm B.numSets (t.2.2 ++ u.2.2))).mpr
      ((mem_compose _ hnf _ _ _).mpr ⟨t, ht, u, hu, hut, rfl⟩)
    have := SP 0 (f 1) _ hm
    rw [Nat.zero_add] at this
    rw [← ht0]
    exact this
  -- loops from `u.2.1` to itself visiting every set on every later segment
  have hloops : ∀ j, BPath B w (f (j + 1)) (f (j + 1 + 1)) u.2.1 u.2.1 (List.range B.numSets) := by
    intro j
    have := SP (f (j + 1)) (f (j + 1 + 1) - f (j + 1)) _
      (by rw [← hxg (j + 1) (j + 1 + 1) (by omega)]; exact hloopu)
    have h1 := hf (j + 1)
    rwa [show f (j + 1) + (f (j + 1 + 1) - f (j + 1)) = f (j + 1 + 1) by omega] at this
  refine glue B w (fun j => if j = 0 then 0 else f j) rfl (fun j => ?_)
    (fun j => if j = 0 then B.start else u.2.1)
    (fun j => if j = 0 then norm B.numSets (t.2.2 ++ u.2.2) else List.range B.numSets) rfl
    (fun j => ?_) (fun j k hk => by simpa using hk)
  · by_cases hj : j = 0
    · subst hj; have := hf 0; simp only [Nat.zero_add] at this; simp; omega
    · simp only [hj, ite_false, Nat.add_one_ne_zero]; exact hf j
  · by_cases hj : j = 0
    · subst hj; simpa using hpre
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simpa using hloops j'

end Ramsey

/-- `inclRamseyN` returns a number only when `L(A) ⊆ L(B)`. -/
theorem inclRamseyN_sound (A B : GAut) (ml lim n : Nat) (h : inclRamseyN A B ml lim = some n) :
    ∀ w, A.Accepts w → B.Accepts w := by
  cases hg : Ramsey.generate A B ml lim with
  | none => simp [inclRamseyN, hg] at h
  | some r =>
      obtain ⟨C, _⟩ := r
      simp only [inclRamseyN, hg] at h
      split at h
      · rename_i hc
        refine Ramsey.check_sound A B _ _ C (fun l t => ?_) (fun y hy => ?_) hc
        · unfold Ramsey.sortG
          rw [Ramsey.mem_dedupAdj, List.mem_mergeSort]
        · rw [Std.HashSet.contains_ofList] at hy
          exact List.contains_iff_mem.mp hy
      · cases h

/-- `inclRamsey` holds only when `L(A) ⊆ L(B)`. -/
theorem inclRamsey_sound (A B : GAut) (ml lim : Nat) (h : inclRamsey A B ml lim = true) :
    ∀ w, A.Accepts w → B.Accepts w := by
  unfold inclRamsey at h
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
  exact inclRamseyN_sound A B ml lim n hn

/-- The kernel checker is sound. -/
theorem checkKernel_sound (A B : GAut) (C : RamseyCert) (h : Ramsey.checkKernel A B C = true) :
    ∀ w, A.Accepts w → B.Accepts w :=
  Ramsey.check_sound A B _ _ C (fun l t => Ramsey.mem_insAll l t)
    (fun _ hx => List.contains_iff_mem.mp hx) h

/-! ## A certificate checked by the kernel

The automaton of `!c <-> Xc` before redirection (state 3 accepts every
word) and after it: the edges into state 3 go to states 1 and 2, whose
union accepts every word.  No simulation relates the two; the Ramsey
certificate below, as `Ramsey.generate` computes it, is checked by the
kernel. -/

namespace RamseyExample

/-- `c`, and its negation. -/
def pc : Bdd := .node 0 .ff .tt
def nc : Bdd := .node 0 .tt .ff

/-- Our automaton of `!c <-> Xc`. -/
def R : GAut :=
  ⟨0, #[[⟨1, nc, []⟩, ⟨2, pc, []⟩], [⟨3, pc, []⟩], [⟨3, nc, []⟩], [⟨3, .tt, []⟩]],
    #[[], [], [], []], 0, false⟩

/-- The redirected automaton. -/
def M : GAut :=
  ⟨0, #[[⟨1, nc, []⟩, ⟨2, pc, []⟩], [⟨1, pc, []⟩, ⟨2, pc, []⟩], [⟨1, nc, []⟩, ⟨2, nc, []⟩]],
    #[[], [], []], 0, false⟩

/-- The certificate for `L(R) ⊆ L(M)`. -/
def cert : RamseyCert where
  letters := [nc, pc]
  graphs := #[[(0, 0, []), (1, 1, []), (2, 2, [])], [(0, 1, []), (2, 1, []), (2, 2, [])],
    [(0, 2, []), (1, 1, []), (1, 2, [])], [(0, 1, []), (0, 2, []), (1, 1, []), (1, 2, [])],
    [(1, 1, []), (1, 2, [])], [(2, 1, []), (2, 2, [])],
    [(0, 1, []), (0, 2, []), (2, 1, []), (2, 2, [])]]
  next := #[#[1, 2], #[5, 6], #[3, 4], #[3, 3], #[4, 4], #[5, 5], #[6, 6]]
  arcs := [⟨3, 3, [], 2⟩, ⟨3, 3, [], 4⟩, ⟨3, 3, [], 3⟩, ⟨3, 3, [], 1⟩, ⟨3, 3, [], 6⟩,
    ⟨3, 3, [], 5⟩, ⟨2, 3, [], 1⟩, ⟨2, 3, [], 6⟩, ⟨2, 3, [], 5⟩, ⟨1, 3, [], 2⟩, ⟨1, 3, [], 4⟩,
    ⟨1, 3, [], 3⟩, ⟨0, 2, [], 2⟩, ⟨0, 3, [], 3⟩, ⟨0, 1, [], 1⟩, ⟨0, 3, [], 6⟩]

/-- Every word of `R` is a word of `M`, by a kernel-checked certificate. -/
theorem incl : ∀ w, R.Accepts w → M.Accepts w :=
  checkKernel_sound R M cert (by decide +kernel)

end RamseyExample

end Ltl2tgba
