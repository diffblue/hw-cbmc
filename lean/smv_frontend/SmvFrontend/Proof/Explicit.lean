/-
Module: correctness of the explicit-state checker on its graph

`check_iff`: for a graph with the properties `Graph.OK` that `build`
establishes, `check g φ` is the set of states that satisfy `φ` in the sense
of `GSat`, which is `CTL.Sat` (`Spec/Logic.lean`) read on the graph.  The
fixed points are exact because a monotone function on subsets of the `n`
states reaches its fixed point within `n + 1` steps (`iterate_up`,
`iterate_down`).  `Proof/Model.lean` connects the graph to the model.
-/

import SmvFrontend.Impl.Trace
namespace Smv
open Explicit

theorem get!_of_lt {α} [Inhabited α] {a : Array α} {k : Nat} (h : k < a.size) :
    a[k]! = a[k] := by
  simp [h]

theorem set_get {g : Graph} {f : Nat → Bool} {k : Nat} (h : k < g.states.size) :
    (g.set f)[k]! = f k := by
  simp [Graph.set, h]

theorem set_size (g : Graph) (f : Nat → Bool) : (g.set f).size = g.states.size := by
  simp [Graph.set]

mutual
theorem Value.eqb_iff : ∀ a b : Value, Value.eqb a b = true ↔ a = b
  | .bool a, .bool b => by simp [Value.eqb]
  | .int a, .int b => by simp [Value.eqb]
  | .enum a, .enum b => by simp [Value.eqb]
  | .word s w b, .word s' w' b' => by simp [Value.eqb, and_assoc]
  | .array lo vs, .array lo' vs' => by
    simp only [Value.eqb, Bool.and_eq_true, beq_iff_eq, Value.array.injEq]
    rw [Value.eqbList_iff vs vs']
  | .bool _, .int _ | .bool _, .enum _ | .bool _, .word .. | .bool _, .array .. => by simp [Value.eqb]
  | .int _, .bool _ | .int _, .enum _ | .int _, .word .. | .int _, .array .. => by simp [Value.eqb]
  | .enum _, .bool _ | .enum _, .int _ | .enum _, .word .. | .enum _, .array .. => by simp [Value.eqb]
  | .word .., .bool _ | .word .., .int _ | .word .., .enum _ | .word .., .array .. => by simp [Value.eqb]
  | .array .., .bool _ | .array .., .int _ | .array .., .enum _ | .array .., .word .. => by simp [Value.eqb]
theorem Value.eqbList_iff : ∀ as bs : List Value, Value.eqbList as bs = true ↔ as = bs
  | [], [] => by simp [Value.eqbList]
  | a :: as, b :: bs => by
    simp only [Value.eqbList, Bool.and_eq_true, List.cons.injEq]
    rw [Value.eqb_iff a b, Value.eqbList_iff as bs]
  | [], _ :: _ => by simp [Value.eqbList]
  | _ :: _, [] => by simp [Value.eqbList]
end

/-- `a` is a subset of `b`, on the first `n` positions -/
def Le (n : Nat) (a b : Sat) : Prop := ∀ k < n, a[k]! = true → b[k]! = true

/-- the number of elements, among the first `n` positions -/
def count (n : Nat) (z : Sat) : Nat := (List.range n).countP (z[·]!)

theorem countP_lt {α} (l : List α) (p q : α → Bool) (hle : ∀ x ∈ l, q x = true → p x = true)
    (hx : ∃ x ∈ l, p x = true ∧ q x = false) : l.countP q < l.countP p := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.countP_cons]
    have hle' : ∀ x ∈ l, q x = true → p x = true := fun x hx => hle x (List.mem_cons_of_mem _ hx)
    have hmono : l.countP q ≤ l.countP p := List.countP_mono_left hle'
    obtain ⟨x, hxl, hpx, hqx⟩ := hx
    rcases List.mem_cons.mp hxl with rfl | hxl
    · simp [hpx, hqx]; omega
    · have := ih hle' ⟨x, hxl, hpx, hqx⟩
      by_cases hq : q a = true
      · have hp := hle a List.mem_cons_self hq; simp [hp, hq]; omega
      · by_cases hp : p a = true <;> simp_all <;> omega

theorem count_le (n : Nat) (z : Sat) : count n z ≤ n := by
  unfold count
  have := List.countP_le_length (p := (z[·]!)) (l := List.range n)
  simpa using this

theorem eq_of_get {n : Nat} {a b : Sat} (ha : a.size = n) (hb : b.size = n)
    (h : ∀ k < n, a[k]! = b[k]!) : a = b := by
  apply Array.ext (by omega)
  intro k hk _
  have := h k (by omega)
  simpa [getElem!_pos, hk, show k < b.size by omega] using this

/-- a decreasing step that changes something decreases the count -/
theorem count_lt_of_le {n : Nat} {a b : Sat} (ha : a.size = n) (hb : b.size = n)
    (hle : Le n b a) (hne : b ≠ a) : count n b < count n a := by
  unfold count
  apply countP_lt
  · intro k hk; exact hle k (List.mem_range.mp hk)
  · refine Classical.byContradiction fun hno => hne (eq_of_get hb ha fun k hk => ?_)
    cases hbk : b[k]! <;> cases hak : a[k]!
    · rfl
    · exact absurd ⟨k, List.mem_range.mpr hk, hak, hbk⟩ hno
    · have := hle k hk hbk; simp_all
    · rfl

/-- Monotone on arrays of size `n` -/
structure Mono (n : Nat) (f : Sat → Sat) : Prop where
  size : ∀ z, z.size = n → (f z).size = n
  mono : ∀ a b, a.size = n → b.size = n → Le n a b → Le n (f a) (f b)

/-- Iterating from a set that `f` shrinks gives a fixed point. -/
theorem iterate_down {n : Nat} {f : Sat → Sat} (hf : Mono n f) :
    ∀ (fuel : Nat) (z : Sat), z.size = n → Le n (f z) z → count n z < fuel →
      f (iterate f z fuel) = iterate f z fuel := by
  intro fuel
  induction fuel with
  | zero => intro z _ _ h; omega
  | succ fuel ih =>
    intro z hz hle hc
    unfold iterate
    simp only
    split
    · rename_i h; exact beq_iff_eq.mp h
    · rename_i h
      have hne : f z ≠ z := fun he => h (beq_iff_eq.mpr he)
      have hfz := hf.size z hz
      have := count_lt_of_le hz hfz hle hne
      exact ih (f z) hfz (hf.mono _ _ hfz hz hle) (by omega)

/-- the number of elements not in the set -/
theorem count_lt_of_ge {n : Nat} {a b : Sat} (ha : a.size = n) (hb : b.size = n)
    (hle : Le n a b) (hne : b ≠ a) : count n a < count n b :=
  count_lt_of_le hb ha hle (Ne.symm hne)

/-- Iterating from a set that `f` grows gives a fixed point. -/
theorem iterate_up {n : Nat} {f : Sat → Sat} (hf : Mono n f) :
    ∀ (fuel : Nat) (z : Sat), z.size = n → Le n z (f z) → n - count n z < fuel →
      f (iterate f z fuel) = iterate f z fuel := by
  intro fuel
  induction fuel with
  | zero => intro z _ _ h; omega
  | succ fuel ih =>
    intro z hz hle hc
    unfold iterate
    simp only
    split
    · rename_i h; exact beq_iff_eq.mp h
    · rename_i h
      have hne : f z ≠ z := fun he => h (beq_iff_eq.mpr he)
      have hfz := hf.size z hz
      have := count_lt_of_ge hz hfz hle hne
      have := count_le n (f z)
      exact ih (f z) hfz (hf.mono _ _ hz hfz hle) (by omega)

/-- A property that `f` preserves holds of every iterate. -/
theorem iterate_inv {f : Sat → Sat} (P : Sat → Prop) (hP : ∀ z, P z → P (f z)) :
    ∀ (fuel : Nat) (z : Sat), P z → P (iterate f z fuel) := by
  intro fuel
  induction fuel with
  | zero => intro z h; simpa [iterate] using h
  | succ fuel ih =>
    intro z h
    unfold iterate
    simp only
    split
    · exact h
    · exact ih _ (hP z h)

theorem any_iff {α} (a : Array α) (p : α → Bool) :
    a.any p = true ↔ ∃ x ∈ a.toList, p x = true := by
  rw [← Array.any_toList, List.any_eq_true]

/-- What `build` guarantees about the graph, for the checker -/
structure Graph.OK (g : Graph) : Prop where
  succ_lt : ∀ k < g.states.size, ∀ t ∈ (g.succ[k]!).toList, t < g.states.size
  cls_lt : ∀ k < g.states.size, ∀ t ∈ (g.cls[k]!).toList, t < g.states.size
  live_fix : ∀ k < g.states.size, g.live[k]! = (g.succ[k]!).any (g.live[·]!)
  live_max : ∀ S : Nat → Prop,
    (∀ k, S k → k < g.states.size ∧ ∃ t ∈ (g.succ[k]!).toList, S t) →
    ∀ k, S k → g.live[k]! = true

/-- an infinite path of the graph -/
def Graph.GPath (g : Graph) (p : Nat → Nat) : Prop :=
  ∀ i, p i < g.states.size ∧ p (i + 1) ∈ (g.succ[p i]!).toList

def consPath (u : Nat) (q : Nat → Nat) : Nat → Nat
  | 0 => u
  | i + 1 => q i

section
variable {g : Graph}

theorem GPath.tail {p : Nat → Nat} (h : g.GPath p) : g.GPath (fun i => p (i + 1)) :=
  fun i => h (i + 1)

theorem GPath.cons {u : Nat} {q : Nat → Nat} (hu : u < g.states.size) (hq : g.GPath q)
    (hu' : q 0 ∈ (g.succ[u]!).toList) : g.GPath (consPath u q) := by
  intro i
  cases i with
  | zero => exact ⟨hu, hu'⟩
  | succ i => exact hq i

theorem path_live (hg : g.OK) {p : Nat → Nat} (hp : g.GPath p) (i : Nat) :
    g.live[p i]! = true :=
  hg.live_max (fun v => ∃ i, p i = v) (by
    rintro k ⟨i, rfl⟩
    exact ⟨(hp i).1, p (i + 1), (hp i).2, i + 1, rfl⟩) (p i) ⟨i, rfl⟩

/-- From a set of states each of which has a successor in the set, an
infinite path stays in the set. -/
theorem path_of_closed (S : Nat → Prop)
    (hS : ∀ v, S v → v < g.states.size ∧ ∃ t ∈ (g.succ[v]!).toList, S t) {u : Nat}
    (hu : S u) : ∃ p, g.GPath p ∧ p 0 = u ∧ ∀ i, S (p i) := by
  classical
  let next : Nat → Nat := fun v =>
    if h : S v then Classical.choose (hS v h).2 else v
  have hnext : ∀ v, S v → next v ∈ (g.succ[v]!).toList ∧ S (next v) := by
    intro v hv
    simp only [next, hv, ↓reduceDIte]
    exact Classical.choose_spec (hS v hv).2
  let p : Nat → Nat := fun i => Nat.rec u (fun _ v => next v) i
  have hp : ∀ i, S (p i) := by
    intro i
    induction i with
    | zero => exact hu
    | succ i ih => exact (hnext _ ih).2
  exact ⟨p, fun i => ⟨(hS _ (hp i)).1, (hnext _ (hp i)).1⟩, rfl, hp⟩

theorem live_iff (hg : g.OK) {k : Nat} (hk : k < g.states.size) :
    g.live[k]! = true ↔ ∃ p, g.GPath p ∧ p 0 = k := by
  constructor
  · intro hl
    obtain ⟨p, hp, h0, _⟩ := path_of_closed (g := g)
      (fun v => v < g.states.size ∧ g.live[v]! = true) (by
        rintro v ⟨hv, hlv⟩
        rw [hg.live_fix v hv, any_iff] at hlv
        obtain ⟨t, ht, hlt⟩ := hlv
        exact ⟨hv, t, ht, hg.succ_lt v hv t ht, hlt⟩) ⟨hk, hl⟩
    exact ⟨p, hp, h0⟩
  · rintro ⟨p, hp, rfl⟩
    exact path_live hg hp 0

theorem ex_get {z : Sat} {k : Nat} (hk : k < g.states.size) :
    (ex g z)[k]! = true ↔
      ∃ t ∈ (g.succ[k]!).toList, g.live[t]! = true ∧ z[t]! = true := by
  simp only [ex, set_get hk, any_iff, Bool.and_eq_true]

theorem cl_get {z : Sat} {k : Nat} (hk : k < g.states.size) :
    (cl g z)[k]! = true ↔ ∃ u ∈ (g.cls[k]!).toList, z[u]! = true := by
  simp only [cl, set_get hk, any_iff]

theorem zipWith_get {f : Bool → Bool → Bool} {a b : Sat} {k : Nat}
    (hk : k < g.states.size) : (zipWith g f a b)[k]! = f a[k]! b[k]! := by
  simp only [zipWith, set_get hk]

/-- `cl` of a set described by the paths from each state -/
theorem cl_paths (hg : g.OK) {z : Sat} {P : (Nat → Nat) → Prop}
    (hz : ∀ u < g.states.size, z[u]! = true ↔ ∃ p, g.GPath p ∧ p 0 = u ∧ P p)
    {k : Nat} (hk : k < g.states.size) :
    (cl g z)[k]! = true ↔ ∃ p, g.GPath p ∧ p 0 ∈ (g.cls[k]!).toList ∧ P p := by
  rw [cl_get hk]
  constructor
  · rintro ⟨u, hu, hzu⟩
    obtain ⟨p, hp, rfl, hP⟩ := (hz u (hg.cls_lt k hk u hu)).mp hzu
    exact ⟨p, hp, hu, hP⟩
  · rintro ⟨p, hp, hu, hP⟩
    exact ⟨p 0, hu, (hz _ (hg.cls_lt k hk _ hu)).mpr ⟨p, hp, rfl, hP⟩⟩

/-- `ex` of a set described, on the live states, by the paths from each -/
theorem ex_paths (hg : g.OK) {z : Sat} {P : (Nat → Nat) → Prop}
    (hz : ∀ u < g.states.size, g.live[u]! = true →
      (z[u]! = true ↔ ∃ p, g.GPath p ∧ p 0 = u ∧ P p))
    {k : Nat} (hk : k < g.states.size) :
    (ex g z)[k]! = true ↔ ∃ p, g.GPath p ∧ p 0 = k ∧ P (fun i => p (i + 1)) := by
  rw [ex_get hk]
  constructor
  · rintro ⟨t, ht, hlt, hzt⟩
    obtain ⟨q, hq, hq0, hP⟩ := (hz t (hg.succ_lt k hk t ht) hlt).mp hzt
    refine ⟨consPath k q, GPath.cons hk hq (hq0 ▸ ht), rfl, ?_⟩
    exact hP
  · rintro ⟨p, hp, rfl, hP⟩
    refine ⟨p 1, (hp 0).2, path_live hg hp 1, ?_⟩
    exact (hz _ (hp 1).1 (path_live hg hp 1)).mpr
      ⟨fun i => p (i + 1), GPath.tail hp, rfl, hP⟩

theorem set_false_get {k : Nat} (hk : k < g.states.size) :
    (g.set fun _ => false)[k]! = false := set_get hk

theorem set_true_get {k : Nat} (hk : k < g.states.size) :
    (g.set fun _ => true)[k]! = true := set_get hk

/-- `ex` is monotone -/
theorem ex_mono (hg : g.OK) {z z' : Sat} (h : Le g.states.size z z') :
    Le g.states.size (ex g z) (ex g z') := by
  intro k hk hz
  rw [ex_get hk] at hz ⊢
  obtain ⟨t, ht, hl, hzt⟩ := hz
  exact ⟨t, ht, hl, h t (hg.succ_lt k hk t ht) hzt⟩

/-- the states from which a path satisfies `C` at some point, and `A`
before -/
def EUs (g : Graph) (A C : Nat → Prop) (u : Nat) : Prop :=
  ∃ p, g.GPath p ∧ p 0 = u ∧ ∃ m, C (p m) ∧ ∀ j < m, A (p j)

theorem eu_iff (hg : g.OK) {a c : Sat} {A C : Nat → Prop}
    (ha : ∀ u < g.states.size, a[u]! = true ↔ A u)
    (hc : ∀ u < g.states.size, c[u]! = true ↔ C u) {u : Nat} (hu : u < g.states.size) :
    (lfp g fun z => zipWith g (· || ·) (zipWith g (· && ·) c g.live)
        (zipWith g (· && ·) a (ex g z)))[u]! = true ↔ EUs g A C u := by
  let F := fun z => zipWith g (· || ·) (zipWith g (· && ·) c g.live)
    (zipWith g (· && ·) a (ex g z))
  have hF : ∀ z, ∀ v < g.states.size, (F z)[v]! = true ↔
      (C v ∧ g.live[v]! = true) ∨ (A v ∧ (ex g z)[v]! = true) := by
    intro z v hv
    simp only [F, zipWith_get hv, Bool.or_eq_true, Bool.and_eq_true, ha v hv, hc v hv]
  have hmono : Mono g.states.size F := by
    refine ⟨fun z _ => set_size g _, fun z z' _ _ hle v hv h => ?_⟩
    rw [hF z' v hv]; rw [hF z v hv] at h
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, ex_mono hg hle v hv h2⟩
  have hz0 : (g.set fun _ => false).size = g.states.size := set_size g _
  have hfix : F (lfp g F) = lfp g F :=
    iterate_up hmono _ _ hz0 (fun k hk h => by rw [set_false_get hk] at h; cases h)
      (by omega)
  show (lfp g F)[u]! = true ↔ _
  constructor
  · -- every iterate is contained in the set
    have := iterate_inv (f := F)
      (fun z => ∀ v < g.states.size, z[v]! = true → EUs g A C v) (by
        intro z hz v hv h
        rcases (hF z v hv).mp h with ⟨hC, hl⟩ | ⟨hA, hex⟩
        · obtain ⟨p, hp, h0⟩ := (live_iff hg hv).mp hl
          exact ⟨p, hp, h0, 0, h0 ▸ hC, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
        · obtain ⟨t, ht, _, hzt⟩ := (ex_get hv).mp hex
          obtain ⟨q, hq, hq0, m, hm, hbefore⟩ := hz t (hg.succ_lt v hv t ht) hzt
          refine ⟨consPath v q, GPath.cons hv hq (hq0 ▸ ht), rfl, m + 1, hm, ?_⟩
          intro j hj
          cases j with
          | zero => exact hA
          | succ j => exact hbefore j (by omega))
      (g.states.size + 1) (g.set fun _ => false)
      (fun v hv h => by rw [set_false_get hv] at h; cases h)
    exact this u hu
  · rintro ⟨p, hp, rfl, m, hm, hbefore⟩
    induction m generalizing p with
    | zero =>
      rw [← hfix, hF _ _ hu]
      exact Or.inl ⟨hm, path_live hg hp 0⟩
    | succ m ih =>
      have h1 := ih (fun i => p (i + 1)) (GPath.tail hp) (hp 1).1 hm
        (fun j hj => hbefore (j + 1) (by omega))
      rw [← hfix, hF _ _ hu]
      exact Or.inr ⟨hbefore 0 (by omega),
        (ex_get hu).mpr ⟨p 1, (hp 0).2, path_live hg hp 1, h1⟩⟩

/-- the states from which a path satisfies `A` everywhere -/
def EGs (g : Graph) (A : Nat → Prop) (u : Nat) : Prop :=
  ∃ p, g.GPath p ∧ p 0 = u ∧ ∀ m, A (p m)

theorem eg_iff (hg : g.OK) {a : Sat} {A : Nat → Prop}
    (ha : ∀ u < g.states.size, a[u]! = true ↔ A u) {u : Nat} (hu : u < g.states.size) :
    (gfp g fun z => zipWith g (· && ·) (zipWith g (· && ·) a g.live) (ex g z))[u]! = true ↔
      EGs g A u := by
  let G := fun z => zipWith g (· && ·) (zipWith g (· && ·) a g.live) (ex g z)
  have hG : ∀ z, ∀ v < g.states.size, (G z)[v]! = true ↔
      (A v ∧ g.live[v]! = true) ∧ (ex g z)[v]! = true := by
    intro z v hv
    simp only [G, zipWith_get hv, Bool.and_eq_true, ha v hv]
  have hmono : Mono g.states.size G := by
    refine ⟨fun z _ => set_size g _, fun z z' _ _ hle v hv h => ?_⟩
    rw [hG z' v hv]; rw [hG z v hv] at h
    exact ⟨h.1, ex_mono hg hle v hv h.2⟩
  have hz0 : (g.set fun _ => true).size = g.states.size := set_size g _
  have hfix : G (gfp g G) = gfp g G :=
    iterate_down hmono _ _ hz0 (fun k hk _ => set_true_get hk)
      (by have := count_le g.states.size (g.set fun _ => true); omega)
  show (gfp g G)[u]! = true ↔ _
  constructor
  · intro h
    obtain ⟨p, hp, h0, hS⟩ := path_of_closed (g := g)
      (fun v => v < g.states.size ∧ (gfp g G)[v]! = true) (by
        rintro v ⟨hv, hR⟩
        rw [← hfix, hG _ v hv, ex_get hv] at hR
        obtain ⟨_, t, ht, _, hRt⟩ := hR
        exact ⟨hv, t, ht, hg.succ_lt v hv t ht, hRt⟩) ⟨hu, h⟩
    refine ⟨p, hp, h0, fun m => ?_⟩
    have := (hS m).2
    rw [← hfix, hG _ _ (hS m).1] at this
    exact this.1.1
  · intro h
    have := iterate_inv (f := G)
      (fun z => ∀ v < g.states.size, EGs g A v → z[v]! = true) (by
        intro z hz v hv ⟨p, hp, h0, hA⟩
        rw [hG z v hv]
        subst h0
        exact ⟨⟨hA 0, path_live hg hp 0⟩, (ex_get hv).mpr
          ⟨p 1, (hp 0).2, path_live hg hp 1,
            hz _ (hp 1).1 ⟨fun i => p (i + 1), GPath.tail hp, rfl, fun m => hA (m + 1)⟩⟩⟩)
      (g.states.size + 1) (g.set fun _ => true) (fun v hv _ => set_true_get hv)
    exact this u hu h

/-- the step of the fold for `EBF` -/
def ebfStep (g : Graph) (lo : Nat) : Sat × Sat → Nat → Sat × Sat :=
  fun (e, acc) k =>
    let acc := if k ≥ lo then zipWith g (· || ·) acc e else acc
    (ex g e, acc)

theorem ebf_fold (hg : g.OK) {A : Nat → Prop} (lo : Nat) :
    ∀ (s j : Nat) (e acc : Sat),
      (∀ v < g.states.size, e[v]! = true ↔ ∃ p, g.GPath p ∧ p 0 = v ∧ A (p j)) →
      (∀ v < g.states.size, acc[v]! = true ↔
        ∃ i < j, lo ≤ i ∧ ∃ p, g.GPath p ∧ p 0 = v ∧ A (p i)) →
      ∀ v < g.states.size,
        ((List.range' j s).foldl (ebfStep g lo) (e, acc)).2[v]! = true ↔
          ∃ i < j + s, lo ≤ i ∧ ∃ p, g.GPath p ∧ p 0 = v ∧ A (p i) := by
  intro s
  induction s with
  | zero => intro j e acc _ hacc v hv; simpa using hacc v hv
  | succ s ih =>
    intro j e acc he hacc v hv
    rw [List.range'_succ, List.foldl_cons]
    have he' : ∀ v < g.states.size, (ex g e)[v]! = true ↔
        ∃ p, g.GPath p ∧ p 0 = v ∧ A (p (j + 1)) := fun v hv =>
      ex_paths hg (P := fun p => A (p j)) (fun u hu _ => he u hu) hv
    have hacc' : ∀ v < g.states.size,
        (if j ≥ lo then zipWith g (· || ·) acc e else acc)[v]! = true ↔
          ∃ i < j + 1, lo ≤ i ∧ ∃ p, g.GPath p ∧ p 0 = v ∧ A (p i) := by
      intro v hv
      split
      · rename_i hj
        rw [zipWith_get hv, Bool.or_eq_true, hacc v hv, he v hv]
        constructor
        · rintro (⟨i, hi, hlo, hp⟩ | hp)
          · exact ⟨i, by omega, hlo, hp⟩
          · exact ⟨j, by omega, hj, hp⟩
        · rintro ⟨i, hi, hlo, hp⟩
          by_cases hij : i = j
          · subst hij; exact Or.inr hp
          · exact Or.inl ⟨i, by omega, hlo, hp⟩
      · rename_i hj
        rw [hacc v hv]
        constructor
        · rintro ⟨i, hi, hlo, hp⟩; exact ⟨i, by omega, hlo, hp⟩
        · rintro ⟨i, hi, hlo, hp⟩
          exact ⟨i, by omega, hlo, hp⟩
    have := ih (j + 1) (ex g e) _ he' hacc' v hv
    simp only [ebfStep] at this ⊢
    rw [this, show j + 1 + s = j + (s + 1) by omega]

theorem ebf_iff (hg : g.OK) {a : Sat} {A : Nat → Prop}
    (ha : ∀ u < g.states.size, a[u]! = true ↔ A u) (lo hi : Int) (hhi : ¬ (hi < 0 || hi < lo.toNat) = true)
    {u : Nat} (hu : u < g.states.size) :
    ((List.range (hi.toNat + 1)).foldl (ebfStep g lo.toNat)
        (zipWith g (· && ·) a g.live, g.set fun _ => false)).2[u]! = true ↔
      ∃ p, g.GPath p ∧ p 0 = u ∧ ∃ m, InBounds lo hi m ∧ A (p m) := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hhi
  rw [List.range_eq_range']
  rw [ebf_fold hg lo.toNat (hi.toNat + 1) 0 _ _ (fun v hv => by
      rw [zipWith_get hv, Bool.and_eq_true, ha v hv, live_iff hg hv]
      constructor
      · rintro ⟨hA, p, hp, rfl⟩; exact ⟨p, hp, rfl, hA⟩
      · rintro ⟨p, hp, rfl, hA⟩; exact ⟨hA, p, hp, rfl⟩)
    (fun v hv => by simp [set_false_get hv]) u hu]
  constructor
  · rintro ⟨i, hi, hlo, p, hp, h0, hA⟩
    exact ⟨p, hp, h0, i, ⟨by omega, by omega⟩, hA⟩
  · rintro ⟨p, hp, h0, m, ⟨h1, h2⟩, hA⟩
    exact ⟨m, by omega, by omega, p, hp, h0, hA⟩

/-- the step of the fold for `EBG` -/
def ebgStep (g : Graph) (a : Sat) (lo : Int) : Nat → Sat → Sat :=
  fun j w =>
    let c := if (j : Int) ≥ lo then a else g.set fun _ => true
    zipWith g (· && ·) c (ex g w)

theorem ebg_fold (hg : g.OK) {a : Sat} {A : Nat → Prop}
    (ha : ∀ u < g.states.size, a[u]! = true ↔ A u) (lo : Int) :
    ∀ (s j : Nat), ∀ v < g.states.size,
      ((List.range' j s).foldr (ebgStep g a lo) g.live)[v]! = true ↔
        ∃ p, g.GPath p ∧ p 0 = v ∧ ∀ i < s, lo ≤ ((j + i : Nat) : Int) → A (p i) := by
  intro s
  induction s with
  | zero =>
    intro j v hv
    simp only [List.range'_zero, List.foldr_nil, live_iff hg hv]
    exact ⟨fun ⟨p, hp, h0⟩ => ⟨p, hp, h0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
      fun ⟨p, hp, h0, _⟩ => ⟨p, hp, h0⟩⟩
  | succ s ih =>
    intro j v hv
    rw [List.range'_succ, List.foldr_cons]
    simp only [ebgStep]
    rw [zipWith_get hv, Bool.and_eq_true,
      ex_paths hg (P := fun p => ∀ i < s, lo ≤ ((j + 1 + i : Nat) : Int) → A (p i))
        (fun u hu _ => ih (j + 1) u hu) hv]
    have hc : (if (j : Int) ≥ lo then a else g.set fun _ => true)[v]! = true ↔
        (lo ≤ (j : Int) → A v) := by
      split
      · rename_i h; rw [ha v hv]; exact ⟨fun h' _ => h', fun h' => h' h⟩
      · rename_i h; simp only [set_true_get hv, true_iff]; intro h'; omega
    rw [hc]
    constructor
    · rintro ⟨hA, p, hp, rfl, hrest⟩
      refine ⟨p, hp, rfl, fun i hi hlo => ?_⟩
      cases i with
      | zero => exact hA (by simpa using hlo)
      | succ i => exact hrest i (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hlo)
    · rintro ⟨p, hp, rfl, hall⟩
      refine ⟨fun hlo => hall 0 (by omega) (by simpa using hlo), p, hp, rfl, fun i hi hlo => ?_⟩
      exact hall (i + 1) (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hlo)

/-- the step of the fold for `EBU` -/
def ebuStep (g : Graph) (a b : Sat) (lo : Int) : Nat → Sat → Sat :=
  fun j v =>
    let here := if (j : Int) ≥ lo then b else g.set fun _ => false
    zipWith g (· || ·) here (zipWith g (· && ·) a (ex g v))

theorem ebu_fold (hg : g.OK) {a c : Sat} {A C : Nat → Prop}
    (ha : ∀ u < g.states.size, a[u]! = true ↔ A u)
    (hc : ∀ u < g.states.size, c[u]! = true ↔ C u) (lo : Int) :
    ∀ (s j : Nat), ∀ v < g.states.size,
      ((List.range' j s).foldr (ebuStep g a (zipWith g (· && ·) c g.live) lo)
          (g.set fun _ => false))[v]! = true ↔
        ∃ p, g.GPath p ∧ p 0 = v ∧ ∃ i < s, lo ≤ ((j + i : Nat) : Int) ∧ C (p i) ∧
          ∀ i' < i, A (p i') := by
  intro s
  induction s with
  | zero =>
    intro j v hv
    simp only [List.range'_zero, List.foldr_nil, set_false_get hv, Bool.false_eq_true,
      false_iff]
    rintro ⟨p, _, _, i, hi, _⟩; omega
  | succ s ih =>
    intro j v hv
    rw [List.range'_succ, List.foldr_cons]
    simp only [ebuStep]
    rw [zipWith_get hv, Bool.or_eq_true, zipWith_get hv, Bool.and_eq_true, ha v hv,
      ex_paths hg (P := fun p => ∃ i < s, lo ≤ ((j + 1 + i : Nat) : Int) ∧ C (p i) ∧
          ∀ i' < i, A (p i')) (fun u hu _ => ih (j + 1) u hu) hv]
    have hh : (if (j : Int) ≥ lo then zipWith g (· && ·) c g.live
        else g.set fun _ => false)[v]! = true ↔ (lo ≤ (j : Int) ∧ C v ∧ g.live[v]! = true) := by
      split
      · rename_i h; rw [zipWith_get hv, Bool.and_eq_true, hc v hv]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
      · rename_i h; simp only [set_false_get hv, Bool.false_eq_true, false_iff]; omega
    rw [hh]
    constructor
    · rintro (⟨hlo, hC, hl⟩ | ⟨hA, p, hp, rfl, i, hi, hlo, hC, hbefore⟩)
      · obtain ⟨p, hp, h0⟩ := (live_iff hg hv).mp hl
        exact ⟨p, hp, h0, 0, by omega, by simpa using hlo, h0 ▸ hC,
          fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩
      · refine ⟨p, hp, rfl, i + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using hlo,
          hC, fun i' hi' => ?_⟩
        cases i' with
        | zero => exact hA
        | succ i' => exact hbefore i' (by omega)
    · rintro ⟨p, hp, rfl, i, hi, hlo, hC, hbefore⟩
      cases i with
      | zero => exact Or.inl ⟨by simpa using hlo, hC, path_live hg hp 0⟩
      | succ i =>
        exact Or.inr ⟨hbefore 0 (by omega), p, hp, rfl, i, by omega,
          by simpa [Nat.add_assoc, Nat.add_comm 1] using hlo, hC,
          fun i' hi' => hbefore (i' + 1) (by omega)⟩

end

/-- The meaning of a CTL formula in a state of the graph, as `CTL.Sat` -/
def GSat (g : Graph) : CTL → Nat → Prop
  | .atom e, k => g.atomAt k e = true
  | .not φ, k => ¬ GSat g φ k
  | .and φ ψ, k => GSat g φ k ∧ GSat g ψ k
  | .or φ ψ, k => GSat g φ k ∨ GSat g ψ k
  | .EX φ, k => ∃ p, g.GPath p ∧ p 0 ∈ (g.cls[k]!).toList ∧ GSat g φ (p 1)
  | .EU φ ψ, k => ∃ p, g.GPath p ∧ p 0 ∈ (g.cls[k]!).toList ∧
      ∃ m, GSat g ψ (p m) ∧ ∀ j < m, GSat g φ (p j)
  | .EG φ, k => ∃ p, g.GPath p ∧ p 0 ∈ (g.cls[k]!).toList ∧ ∀ m, GSat g φ (p m)
  | .EBF lo hi φ, k => ∃ p, g.GPath p ∧ p 0 ∈ (g.cls[k]!).toList ∧
      ∃ m, InBounds lo hi m ∧ GSat g φ (p m)
  | .EBG lo hi φ, k => ∃ p, g.GPath p ∧ p 0 ∈ (g.cls[k]!).toList ∧
      ∀ m, InBounds lo hi m → GSat g φ (p m)
  | .EBU lo hi φ ψ, k => ∃ p, g.GPath p ∧ p 0 ∈ (g.cls[k]!).toList ∧
      ∃ m, InBounds lo hi m ∧ GSat g ψ (p m) ∧ ∀ j < m, GSat g φ (p j)

/-- `check` computes `GSat` -/
theorem check_iff {g : Graph} (hg : g.OK) :
    ∀ (φ : CTL) (k : Nat), k < g.states.size → ((check g φ)[k]! = true ↔ GSat g φ k) := by
  intro φ
  induction φ with
  | atom e => intro k hk; simp [check, GSat, set_get hk]
  | not φ ih => intro k hk; simp [check, GSat, set_get hk, ← ih k hk]
  | and φ ψ ih₁ ih₂ =>
    intro k hk; simp [check, GSat, zipWith_get hk, ← ih₁ k hk, ← ih₂ k hk]
  | or φ ψ ih₁ ih₂ =>
    intro k hk; simp [check, GSat, zipWith_get hk, ← ih₁ k hk, ← ih₂ k hk]
  | EX φ ih =>
    intro k hk
    simp only [check, GSat]
    refine cl_paths hg (P := fun p => GSat g φ (p 1)) (fun u hu => ?_) hk
    exact ex_paths hg (P := fun p => GSat g φ (p 0)) (fun t ht hlt => by
      rw [ih t ht]
      obtain ⟨q, hq, hq0⟩ := (live_iff hg ht).mp hlt
      exact ⟨fun h => ⟨q, hq, hq0, hq0 ▸ h⟩, fun ⟨p, _, h0, h⟩ => h0 ▸ h⟩) hu
  | EU φ ψ ih₁ ih₂ =>
    intro k hk
    simp only [check, GSat]
    exact cl_paths hg (P := fun p => ∃ m, GSat g ψ (p m) ∧ ∀ j < m, GSat g φ (p j))
      (fun u hu => eu_iff hg (A := GSat g φ) (C := GSat g ψ) ih₁ ih₂ hu) hk
  | EG φ ih =>
    intro k hk
    simp only [check, GSat]
    exact cl_paths hg (P := fun p => ∀ m, GSat g φ (p m))
      (fun u hu => eg_iff hg (A := GSat g φ) ih hu) hk
  | EBF lo hi φ ih =>
    intro k hk
    simp only [check, GSat]
    split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [set_false_get hk, Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, m, ⟨h1, h2⟩, _⟩
      omega
    · rename_i h
      exact cl_paths hg (P := fun p => ∃ m, InBounds lo hi m ∧ GSat g φ (p m))
        (fun u hu => ebf_iff hg ih lo hi h hu) hk
  | EBG lo hi φ ih =>
    intro k hk
    simp only [check, GSat]
    split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      refine cl_paths hg (P := fun p => ∀ m, InBounds lo hi m → GSat g φ (p m))
        (fun u hu => ?_) hk
      rw [live_iff hg hu]
      exact ⟨fun ⟨p, hp, h0⟩ => ⟨p, hp, h0, fun m ⟨h1, h2⟩ => by omega⟩,
        fun ⟨p, hp, h0, _⟩ => ⟨p, hp, h0⟩⟩
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at h
      refine cl_paths hg (P := fun p => ∀ m, InBounds lo hi m → GSat g φ (p m))
        (fun u hu => ?_) hk
      rw [List.foldl_reverse, List.range_eq_range']
      refine Iff.trans (ebg_fold hg ih lo (hi.toNat + 1) 0 u hu) ?_
      constructor
      · rintro ⟨p, hp, h0, hall⟩
        exact ⟨p, hp, h0, fun m ⟨h1, h2⟩ => hall m (by omega) (by simpa using h1)⟩
      · rintro ⟨p, hp, h0, hall⟩
        exact ⟨p, hp, h0, fun i hi hlo => hall i ⟨by simpa using hlo, by omega⟩⟩
  | EBU lo hi φ ψ ih₁ ih₂ =>
    intro k hk
    simp only [check, GSat]
    split
    · rename_i h
      simp only [cl_get hk]
      constructor
      · rintro ⟨u, hu, hz⟩
        rw [set_false_get (hg.cls_lt k hk u hu)] at hz; cases hz
      · rintro ⟨_, _, _, m, ⟨h1, h2⟩, _⟩; omega
    · rename_i h
      simp only [Int.not_lt] at h
      refine cl_paths hg
        (P := fun p => ∃ m, InBounds lo hi m ∧ GSat g ψ (p m) ∧ ∀ j < m, GSat g φ (p j))
        (fun u hu => ?_) hk
      rw [List.foldl_reverse, List.range_eq_range']
      refine Iff.trans (ebu_fold hg ih₁ ih₂ lo (hi.toNat + 1) 0 u hu) ?_
      constructor
      · rintro ⟨p, hp, h0, i, hi, hlo, hC, hA⟩
        exact ⟨p, hp, h0, i, ⟨by simpa using hlo, by omega⟩, hC, hA⟩
      · rintro ⟨p, hp, h0, m, ⟨h1, h2⟩, hC, hA⟩
        exact ⟨p, hp, h0, m, by omega, by simpa using h1, hC, hA⟩

end Smv
