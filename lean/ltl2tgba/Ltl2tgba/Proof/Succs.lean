/-
Module: Proofs — the successors of a tableau state

`succs` (`Impl/Succs.lean`) computes the successors without multiplying
out the choice lists of `expand`.  It stays within the specification in
both directions, up to choices that need fewer obligations:

* `fexpand_sound`, `succs_sound`: every computed choice, on each letter
  of its label, is backed by a choice of the specification on that letter
  whose next obligations and postponed untils are among its own;
* `fexpand_complete`, `succsRaw_complete`: every choice of the
  specification, on each letter of its label (and of the context), is
  matched by a computed choice on that letter whose next obligations and
  postponed untils are among its own.

Subsumption keeps both: a choice is only narrowed on letters where a kept
choice that needs no more applies.  The obligation masks only change how
sets are stored: `Key.toList` is the set a key stands for, and the
inclusion test `Key.sub` is sound for it.
-/

import Ltl2tgba.Proof.Tableau

namespace Ltl2tgba

private theorem ite_t {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_f {p : Prop} [Decidable p] {α : Sort _} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-! ## Fast equality -/

theorem Nnf.feq_iff (a b : Nnf) : a.feq b = true ↔ a = b :=
  @decide_eq_true_iff _ (Nnf.fastDecEq a b)

theorem memF_iff (x : Nnf) (l : List Nnf) : memF x l = true ↔ x ∈ l := by
  simp only [memF, List.any_eq_true, Nnf.feq_iff]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-! ## Obligation masks -/

theorem idxOf_spec (f : Nnf) : ∀ (tbl : List Nnf) (i : Nat), idxOf f tbl = some i → tbl[i]? = some f
  | [], _, h => by simp [idxOf] at h
  | g :: gs, i, h => by
      unfold idxOf at h
      by_cases hg : f.feq g = true
      · rw [ite_t hg] at h
        cases h
        simp [(Nnf.feq_iff f g).mp hg]
      · rw [ite_f hg] at h
        cases hi : idxOf f gs with
        | none => rw [hi] at h; cases h
        | some j =>
            rw [hi] at h
            cases h
            simpa using idxOf_spec f gs j hi

theorem mem_ofMask (f : Nnf) : ∀ (tbl : List Nnf) (m : Nat),
    f ∈ ofMask tbl m ↔ ∃ i, tbl[i]? = some f ∧ m.testBit i = true
  | [], m => by simp [ofMask]
  | g :: gs, m => by
      have ih := mem_ofMask f gs (m / 2)
      have key : (∃ i, (g :: gs)[i]? = some f ∧ m.testBit i = true) ↔
          (m % 2 = 1 ∧ g = f) ∨ ∃ i, gs[i]? = some f ∧ (m / 2).testBit i = true := by
        constructor
        · rintro ⟨i, hi, hb⟩
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
              rw [Nat.testBit_zero] at hb
              exact Or.inl ⟨by simpa using hb, hi⟩
          | succ j =>
              simp only [List.getElem?_cons_succ] at hi
              rw [Nat.testBit_succ] at hb
              exact Or.inr ⟨j, hi, hb⟩
        · rintro (⟨hm, rfl⟩ | ⟨j, hj, hb⟩)
          · exact ⟨0, by simp, by rw [Nat.testBit_zero]; simpa using hm⟩
          · exact ⟨j + 1, by simpa using hj, by rw [Nat.testBit_succ]; exact hb⟩
      rw [key]
      unfold ofMask
      by_cases hm : m % 2 = 1
      · rw [ite_t hm, List.mem_cons, ih]
        constructor
        · rintro (rfl | h)
          · exact Or.inl ⟨hm, rfl⟩
          · exact Or.inr h
        · rintro (⟨_, rfl⟩ | h)
          · exact Or.inl rfl
          · exact Or.inr h
      · rw [ite_f hm, ih]
        constructor
        · exact Or.inr
        · rintro (⟨h, _⟩ | h)
          · exact absurd h hm
          · exact h

theorem Key.mem_toList (tbl : List Nnf) (k : Key) (f : Nnf) :
    f ∈ k.toList tbl ↔ f ∈ ofMask tbl k.mask ∨ f ∈ k.extra := by
  simp [Key.toList]

theorem Key.mem_empty (tbl : List Nnf) (f : Nnf) : f ∉ Key.empty.toList tbl := by
  rw [Key.mem_toList, mem_ofMask]
  simp [Key.empty]

theorem Key.mem_add (tbl : List Nnf) (k : Key) (f g : Nnf) :
    g ∈ (k.add tbl f).toList tbl ↔ g = f ∨ g ∈ k.toList tbl := by
  unfold Key.add
  cases hi : idxOf f tbl with
  | none =>
      simp only [Key.mem_toList, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  | some i =>
      have hf := idxOf_spec f tbl i hi
      simp only [Key.mem_toList, mem_ofMask, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, hb | rfl⟩ | h)
        · exact Or.inr (Or.inl ⟨j, hj, hb⟩)
        · rw [hf] at hj; cases hj; exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | ⟨j, hj, hb⟩ | h)
        · exact Or.inl ⟨i, hf, Or.inr rfl⟩
        · exact Or.inl ⟨j, hj, Or.inl hb⟩
        · exact Or.inr h

theorem Key.mem_ofList (tbl : List Nnf) (l : List Nnf) (f : Nnf) :
    f ∈ (Key.ofList tbl l).toList tbl ↔ f ∈ l := by
  have key : ∀ (l : List Nnf) (k : Key),
      f ∈ (l.foldl (Key.add tbl) k).toList tbl ↔ f ∈ l ∨ f ∈ k.toList tbl := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons g gs ih =>
        intro k
        rw [List.foldl_cons, ih, Key.mem_add, List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · rintro ((h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
  unfold Key.ofList
  rw [key]
  exact ⟨fun h => h.elim id fun h => absurd h (Key.mem_empty tbl f), Or.inl⟩

theorem Key.mem_union (tbl : List Nnf) (a b : Key) (f : Nnf) :
    f ∈ (a.union b).toList tbl ↔ f ∈ a.toList tbl ∨ f ∈ b.toList tbl := by
  simp only [Key.union, Key.mem_toList, mem_ofMask, Nat.testBit_or, Bool.or_eq_true,
    List.mem_append]
  constructor
  · rintro (⟨i, hi, hb | hb⟩ | h | h)
    · exact Or.inl (Or.inl ⟨i, hi, hb⟩)
    · exact Or.inr (Or.inl ⟨i, hi, hb⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((⟨i, hi, hb⟩ | h) | (⟨i, hi, hb⟩ | h))
    · exact Or.inl ⟨i, hi, Or.inl hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨i, hi, Or.inr hb⟩
    · exact Or.inr (Or.inr h)

theorem Key.sub_sound (tbl : List Nnf) (a b : Key) (h : a.sub b = true) (f : Nnf)
    (hf : f ∈ a.toList tbl) : f ∈ b.toList tbl := by
  simp only [Key.sub, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, memF_iff] at h
  rw [Key.mem_toList] at hf ⊢
  rcases hf with hf | hf
  · rw [mem_ofMask] at hf ⊢
    obtain ⟨i, hi, hb⟩ := hf
    refine Or.inl ⟨i, hi, ?_⟩
    have := congrArg (fun m => m.testBit i) h.1
    simp only [Nat.testBit_and, hb] at this
    simpa using this
  · exact Or.inr (h.2 f hf)

/-! ## Choices that need no more -/

/-- `c` needs no more than `d`: its next obligations and postponed untils
are among those of `d`. -/
def Le (c d : Choice) : Prop :=
  (∀ h, h ∈ c.next → h ∈ d.next) ∧ (∀ u, u ∈ c.pending → u ∈ d.pending)

theorem Le.refl (c : Choice) : Le c c := ⟨fun _ h => h, fun _ h => h⟩

theorem Le.trans {a b c : Choice} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  ⟨fun h hh => h2.1 h (h1.1 h hh), fun u hu => h2.2 u (h1.2 u hu)⟩

theorem Le.conj {a1 a2 b1 b2 : Choice} (h1 : Le a1 b1) (h2 : Le a2 b2) :
    Le (a1.conj a2) (b1.conj b2) := by
  simp only [Le, Choice.conj, List.mem_append] at *
  exact ⟨fun h hh => hh.elim (fun x => Or.inl (h1.1 h x)) (fun x => Or.inr (h2.1 h x)),
    fun u hu => hu.elim (fun x => Or.inl (h1.2 u x)) (fun x => Or.inr (h2.2 u x))⟩

section IChoice

variable (tbl : List Nnf)

theorem IChoice.le_sound {c d : IChoice} (h : c.le d = true) :
    Le (c.toChoice tbl) (d.toChoice tbl) := by
  simp only [IChoice.le, Bool.and_eq_true] at h
  exact ⟨Key.sub_sound tbl _ _ h.1, Key.sub_sound tbl _ _ h.2⟩

/-- The conjunction of two `IChoice`s stands for the conjunction of the
choices, up to the order of obligations. -/
theorem IChoice.conj_le (c d : IChoice) :
    Le ((c.conj d).toChoice tbl) ((c.toChoice tbl).conj (d.toChoice tbl)) ∧
      Le ((c.toChoice tbl).conj (d.toChoice tbl)) ((c.conj d).toChoice tbl) := by
  simp only [Le, IChoice.toChoice, IChoice.conj, Choice.conj, List.mem_append, Key.mem_union]
  exact ⟨⟨fun _ h => h, fun _ h => h⟩, ⟨fun _ h => h, fun _ h => h⟩⟩

theorem IChoice.le_conj_left (c d : IChoice) : Le (c.toChoice tbl) ((c.conj d).toChoice tbl) := by
  simp only [Le, IChoice.toChoice, IChoice.conj, Key.mem_union]
  exact ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩

theorem IChoice.le_conj_right (c d : IChoice) : Le (d.toChoice tbl) ((c.conj d).toChoice tbl) := by
  simp only [Le, IChoice.toChoice, IChoice.conj, Key.mem_union]
  exact ⟨fun _ h => Or.inr h, fun _ h => Or.inr h⟩

theorem IChoice.conj_eval (v : Nat → Bool) (c d : IChoice) :
    (c.conj d).label.eval v = (c.label.eval v && d.label.eval v) := by
  simp [IChoice.conj, Bdd.eval_and]

theorem IChoice.ofChoice_le (c : Choice) :
    Le ((IChoice.ofChoice tbl c).toChoice tbl) c ∧ Le c ((IChoice.ofChoice tbl c).toChoice tbl) := by
  simp only [Le, IChoice.toChoice, IChoice.ofChoice, Key.mem_ofList]
  exact ⟨⟨fun _ h => h, fun _ h => h⟩, ⟨fun _ h => h, fun _ h => h⟩⟩

/-! ## Subsumption -/

theorem narrow_eval (d : IChoice) (v : Nat → Bool) :
    ∀ (kept : List IChoice) (lab : Bdd), (kept.foldl (narrow d) lab).eval v = true ↔
      lab.eval v = true ∧ ∀ c, c ∈ kept → c.le d = true → c.label.eval v = false
  | [], lab => by simp
  | c :: cs, lab => by
      rw [List.foldl_cons, narrow_eval d v cs]
      unfold narrow
      by_cases hl : lab = .ff
      · subst hl; simp [Bdd.eval]
      · rw [ite_f hl]
        by_cases hc : c.le d = true
        · rw [ite_t hc, Bdd.eval_andNot]
          constructor
          · rintro ⟨h1, h2⟩
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
            refine ⟨h1.1, fun c' hc' hle => ?_⟩
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact h1.2
            · exact h2 c' hc' hle
          · rintro ⟨h1, h2⟩
            refine ⟨by simp [h1, h2 c (List.mem_cons_self ..) hc], fun c' hc' hle =>
              h2 c' (List.mem_cons_of_mem _ hc') hle⟩
        · rw [ite_f hc]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun c' hc' hle => ?_⟩
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact absurd hle hc
            · exact h2 c' hc' hle
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun c' hc' hle => h2 c' (List.mem_cons_of_mem _ hc') hle⟩

theorem mem_insertKey (d k : IChoice) : ∀ kept, k ∈ insertKey d kept →
    k ∈ kept ∨ k = d ∨ ∃ c, c ∈ kept ∧ d.le c = true ∧ k = ⟨c.label.or d.label, c.next, c.pending⟩
  | [], h => by simp only [insertKey, List.mem_singleton] at h; exact Or.inr (Or.inl h)
  | c :: cs, h => by
      unfold insertKey at h
      by_cases hk : (c.le d && d.le c) = true
      · rw [ite_t hk] at h
        simp only [Bool.and_eq_true] at hk
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inr ⟨c, List.mem_cons_self .., hk.2, rfl⟩)
        · exact Or.inl (List.mem_cons_of_mem _ h)
      · rw [ite_f hk] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (List.mem_cons_self ..)
        · rcases mem_insertKey d k cs h with h | h | ⟨c', hc', h1, h2⟩
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩)

theorem insertKey_keeps (d : IChoice) (v : Nat → Bool) : ∀ kept c, c ∈ kept →
    ∃ k, k ∈ insertKey d kept ∧ k.next = c.next ∧ k.pending = c.pending ∧
      (c.label.eval v = true → k.label.eval v = true)
  | [], _, h => absurd h List.not_mem_nil
  | e :: es, c, h => by
      unfold insertKey
      by_cases hk : (e.le d && d.le e) = true
      · rw [ite_t hk]
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, List.mem_cons_self .., rfl, rfl, fun hv => by simp [Bdd.eval_or, hv]⟩
        · exact ⟨c, List.mem_cons_of_mem _ h, rfl, rfl, id⟩
      · rw [ite_f hk]
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨c, List.mem_cons_self .., rfl, rfl, id⟩
        · obtain ⟨k, h1, h2, h3, h4⟩ := insertKey_keeps d v es c h
          exact ⟨k, List.mem_cons_of_mem _ h1, h2, h3, h4⟩

theorem insertKey_new (d : IChoice) (v : Nat → Bool) : ∀ kept,
    ∃ k, k ∈ insertKey d kept ∧ Le (k.toChoice tbl) (d.toChoice tbl) ∧
      (d.label.eval v = true → k.label.eval v = true)
  | [] => ⟨d, by simp [insertKey], Le.refl _, id⟩
  | e :: es => by
      unfold insertKey
      by_cases hk : (e.le d && d.le e) = true
      · rw [ite_t hk]
        simp only [Bool.and_eq_true] at hk
        refine ⟨_, List.mem_cons_self .., ?_, fun hv => by simp [Bdd.eval_or, hv]⟩
        exact IChoice.le_sound tbl hk.1
      · rw [ite_f hk]
        obtain ⟨k, h1, h2, h3⟩ := insertKey_new d v es
        exact ⟨k, List.mem_cons_of_mem _ h1, h2, h3⟩

theorem subsume_fold_sound (L0 : List IChoice) : ∀ (l kept : List IChoice),
    (∀ x, x ∈ l → x ∈ L0) →
    (∀ k, k ∈ kept → ∀ v, k.label.eval v = true →
      ∃ x, x ∈ L0 ∧ x.label.eval v = true ∧ Le (x.toChoice tbl) (k.toChoice tbl)) →
    ∀ k, k ∈ l.foldl subsumeStep kept → ∀ v, k.label.eval v = true →
      ∃ x, x ∈ L0 ∧ x.label.eval v = true ∧ Le (x.toChoice tbl) (k.toChoice tbl)
  | [], _, _, hk => hk
  | d :: l, kept, hl, hk => by
      rw [List.foldl_cons]
      apply subsume_fold_sound L0 l _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      intro k hkm v hv
      unfold subsumeStep at hkm
      by_cases hff : kept.foldl (narrow d) d.label = .ff
      · rw [ite_t hff] at hkm; exact hk k hkm v hv
      · rw [ite_f hff] at hkm
        rcases mem_insertKey _ k kept hkm with h | rfl | ⟨c, hc, hle, rfl⟩
        · exact hk k h v hv
        · have := ((narrow_eval d v kept _).mp hv).1
          exact ⟨d, hl d (List.mem_cons_self ..), this, Le.refl _⟩
        · simp only [Bdd.eval_or, Bool.or_eq_true] at hv
          rcases hv with hv | hv
          · obtain ⟨x, hx, hxv, hxl⟩ := hk c hc v hv
            exact ⟨x, hx, hxv, hxl⟩
          · have := ((narrow_eval d v kept _).mp hv).1
            exact ⟨d, hl d (List.mem_cons_self ..), this, IChoice.le_sound tbl hle⟩

theorem subsume_fold_complete : ∀ (l kept : List IChoice) (Q : IChoice → Prop),
    (∀ x, Q x → ∀ v, x.label.eval v = true →
      ∃ k, k ∈ kept ∧ k.label.eval v = true ∧ Le (k.toChoice tbl) (x.toChoice tbl)) →
    ∀ x, (Q x ∨ x ∈ l) → ∀ v, x.label.eval v = true →
      ∃ k, k ∈ l.foldl subsumeStep kept ∧ k.label.eval v = true ∧
        Le (k.toChoice tbl) (x.toChoice tbl)
  | [], _, _, hQ, x, hx, v, hv => by
      rcases hx with hx | hx
      · exact hQ x hx v hv
      · exact absurd hx List.not_mem_nil
  | d :: l, kept, Q, hQ, x, hx, v, hv => by
      rw [List.foldl_cons]
      refine subsume_fold_complete l _ (fun y => Q y ∨ y = d) ?_ x ?_ v hv
      · intro y hy v' hv'
        -- a witness in `kept` survives the step
        have surv : ∀ c, c ∈ kept → c.label.eval v' = true →
            ∃ k, k ∈ subsumeStep kept d ∧ k.label.eval v' = true ∧
              Le (k.toChoice tbl) (c.toChoice tbl) := by
          intro c hc hcv
          unfold subsumeStep
          by_cases hff : kept.foldl (narrow d) d.label = .ff
          · rw [ite_t hff]; exact ⟨c, hc, hcv, Le.refl _⟩
          · rw [ite_f hff]
            obtain ⟨k, h1, h2, h3, h4⟩ := insertKey_keeps _ v' kept c hc
            refine ⟨k, h1, h4 hcv, ?_⟩
            simp only [Le, IChoice.toChoice, h2, h3]
            exact ⟨fun _ h => h, fun _ h => h⟩
        rcases hy with hy | rfl
        · obtain ⟨c, hc, hcv, hcl⟩ := hQ y hy v' hv'
          obtain ⟨k, h1, h2, h3⟩ := surv c hc hcv
          exact ⟨k, h1, h2, h3.trans hcl⟩
        · by_cases hn : (kept.foldl (narrow y) y.label).eval v' = true
          · have hff : kept.foldl (narrow y) y.label ≠ .ff := ne_ff_of_eval hn
            unfold subsumeStep
            rw [ite_f hff]
            obtain ⟨k, h1, h2, h3⟩ := insertKey_new tbl ⟨kept.foldl (narrow y) y.label, y.next,
              y.pending⟩ v' kept
            exact ⟨k, h1, h3 hn, h2⟩
          · have : ¬ (∀ c, c ∈ kept → c.le y = true → c.label.eval v' = false) := fun h =>
              hn ((narrow_eval y v' kept _).mpr ⟨hv', h⟩)
            simp only [Classical.not_forall, Bool.not_eq_false] at this
            obtain ⟨c, hc, hle, hcv⟩ := this
            obtain ⟨k, h1, h2, h3⟩ := surv c hc hcv
            exact ⟨k, h1, h2, h3.trans (IChoice.le_sound tbl hle)⟩
      · rcases hx with hx | hx
        · exact Or.inl (Or.inl hx)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hx

theorem subsume_sound (l : List IChoice) (k : IChoice) (hk : k ∈ subsume l) (v : Nat → Bool)
    (hv : k.label.eval v = true) :
    ∃ x, x ∈ l ∧ x.label.eval v = true ∧ Le (x.toChoice tbl) (k.toChoice tbl) :=
  subsume_fold_sound tbl l _ [] (fun _ hx => List.mem_mergeSort.mp hx)
    (fun _ h => absurd h List.not_mem_nil) k hk v hv

theorem subsume_complete (l : List IChoice) (x : IChoice) (hx : x ∈ l) (v : Nat → Bool)
    (hv : x.label.eval v = true) :
    ∃ k, k ∈ subsume l ∧ k.label.eval v = true ∧ Le (k.toChoice tbl) (x.toChoice tbl) :=
  subsume_fold_complete tbl _ [] (fun _ => False) (fun _ h => absurd h id) x
    (Or.inr (List.mem_mergeSort.mpr hx)) v hv

/-! ## Sound and complete lists -/

/-- `c` is backed by the choices `S`: on each of its letters some choice
of `S` that needs no more applies. -/
def Backed (S : List Choice) (c : Choice) : Prop :=
  ∀ v, c.label.eval v = true → ∃ d, d ∈ S ∧ d.label.eval v = true ∧ Le d c

/-- `l` matches the choices `S` on the letters of `ctx`. -/
def Matched (l : List IChoice) (ctx : Bdd) (S : List Choice) : Prop :=
  ∀ d, d ∈ S → ∀ v, d.label.eval v = true → ctx.eval v = true →
    ∃ c, c ∈ l ∧ c.label.eval v = true ∧ Le (c.toChoice tbl) d

theorem backed_subsume {S : List Choice} {l : List IChoice}
    (h : ∀ x, x ∈ l → Backed S (x.toChoice tbl)) : ∀ k, k ∈ subsume l → Backed S (k.toChoice tbl) := by
  intro k hk v hv
  obtain ⟨x, hx, hxv, hxl⟩ := subsume_sound tbl l k hk v hv
  obtain ⟨d, hd, hdv, hdl⟩ := h x hx v hxv
  exact ⟨d, hd, hdv, hdl.trans hxl⟩

theorem matched_subsume {S : List Choice} {l : List IChoice} {ctx : Bdd}
    (h : Matched tbl l ctx S) : Matched tbl (subsume l) ctx S := by
  intro d hd v hv hc
  obtain ⟨x, hx, hxv, hxl⟩ := h d hd v hv hc
  obtain ⟨k, hk, hkv, hkl⟩ := subsume_complete tbl l x hx v hxv
  exact ⟨k, hk, hkv, hkl.trans hxl⟩

theorem mem_restrict {ctx : Bdd} {l : List IChoice} {c : IChoice} (h : c ∈ restrict ctx l) :
    c ∈ l := (List.mem_filter.mp h).1

theorem matched_restrict {S : List Choice} {l : List IChoice} {ctx : Bdd}
    (h : Matched tbl l ctx S) : Matched tbl (restrict ctx l) ctx S := by
  intro d hd v hv hc
  obtain ⟨x, hx, hxv, hxl⟩ := h d hd v hv hc
  refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hxv, hxl⟩
  have : (x.label.and ctx).eval v = true := by rw [Bdd.eval_and, hxv, hc]; rfl
  simpa using ne_ff_of_eval this

theorem mem_cproduct {ctx : Bdd} {l1 l2 : List IChoice} {c : IChoice}
    (h : c ∈ cproduct ctx l1 l2) : ∃ c1, c1 ∈ l1 ∧ ∃ c2, c2 ∈ l2 ∧ c = c1.conj c2 := by
  simp only [cproduct, List.mem_flatMap, List.mem_filter, List.mem_map] at h
  obtain ⟨c1, h1, ⟨c2, h2, rfl⟩, _⟩ := h
  exact ⟨c1, h1, c2, h2, rfl⟩

theorem mem_iproduct {l1 l2 : List IChoice} {c : IChoice}
    (h : c ∈ iproduct l1 l2) : ∃ c1, c1 ∈ l1 ∧ ∃ c2, c2 ∈ l2 ∧ c = c1.conj c2 := by
  simp only [iproduct, List.mem_flatMap, List.mem_filter, List.mem_map] at h
  obtain ⟨c1, h1, ⟨c2, h2, rfl⟩, _⟩ := h
  exact ⟨c1, h1, c2, h2, rfl⟩

theorem conj_mem_cproduct {ctx : Bdd} {l1 l2 : List IChoice} {c1 c2 : IChoice} (h1 : c1 ∈ l1)
    (h2 : c2 ∈ l2) {v : Nat → Bool} (hv : (c1.conj c2).label.eval v = true)
    (hc : ctx.eval v = true) : c1.conj c2 ∈ cproduct ctx l1 l2 := by
  simp only [cproduct, List.mem_flatMap, List.mem_filter, List.mem_map]
  refine ⟨c1, h1, ⟨c2, h2, rfl⟩, ?_⟩
  have : ((c1.conj c2).label.and ctx).eval v = true := by rw [Bdd.eval_and, hv, hc]; rfl
  simpa using ne_ff_of_eval this

theorem conj_mem_iproduct {l1 l2 : List IChoice} {c1 c2 : IChoice} (h1 : c1 ∈ l1)
    (h2 : c2 ∈ l2) {v : Nat → Bool} (hv : (c1.conj c2).label.eval v = true) :
    c1.conj c2 ∈ iproduct l1 l2 := by
  simp only [iproduct, List.mem_flatMap, List.mem_filter, List.mem_map]
  exact ⟨c1, h1, ⟨c2, h2, rfl⟩, by simpa using ne_ff_of_eval hv⟩

theorem backed_conj {S1 S2 : List Choice} {c1 c2 : IChoice} (h1 : Backed S1 (c1.toChoice tbl))
    (h2 : Backed S2 (c2.toChoice tbl)) : Backed (product S1 S2) ((c1.conj c2).toChoice tbl) := by
  intro v hv
  rw [IChoice.toChoice, IChoice.conj_eval, Bool.and_eq_true] at hv
  obtain ⟨d1, hd1, hv1, hl1⟩ := h1 v hv.1
  obtain ⟨d2, hd2, hv2, hl2⟩ := h2 v hv.2
  exact ⟨d1.conj d2, conj_mem_product hd1 hd2 hv1 hv2, by rw [conj_eval, hv1, hv2]; rfl,
    (Le.conj hl1 hl2).trans (IChoice.conj_le tbl c1 c2).2⟩

theorem matched_cproduct {S1 S2 : List Choice} {l1 l2 : List IChoice} {ctx : Bdd}
    (h1 : Matched tbl l1 ctx S1) (h2 : Matched tbl l2 ctx S2) :
    Matched tbl (cproduct ctx l1 l2) ctx (product S1 S2) := by
  intro d hd v hv hc
  obtain ⟨d1, hd1, d2, hd2, rfl, _⟩ := (mem_product _ _ _).mp hd
  rw [conj_eval, Bool.and_eq_true] at hv
  obtain ⟨c1, hc1, hv1, hl1⟩ := h1 d1 hd1 v hv.1 hc
  obtain ⟨c2, hc2, hv2, hl2⟩ := h2 d2 hd2 v hv.2 hc
  have hcv : (c1.conj c2).label.eval v = true := by rw [IChoice.conj_eval, hv1, hv2]; rfl
  exact ⟨c1.conj c2, conj_mem_cproduct hc1 hc2 hcv hc, hcv,
    (IChoice.conj_le tbl c1 c2).1.trans (Le.conj hl1 hl2)⟩

/-! ## Expansion -/

theorem backed_mono {S S' : List Choice} {c : Choice}
    (hS : ∀ d v, d ∈ S → d.label.eval v = true →
      ∃ d', d' ∈ S' ∧ d'.label.eval v = true ∧ Le d' d) (h : Backed S c) : Backed S' c := by
  intro v hv
  obtain ⟨d, hd, hdv, hdl⟩ := h v hv
  obtain ⟨d', hd', hdv', hdl'⟩ := hS d v hd hdv
  exact ⟨d', hd', hdv', hdl'.trans hdl⟩

theorem matched_mono {S S' : List Choice} {l : List IChoice} {ctx : Bdd}
    (hS : ∀ d v, d ∈ S' → d.label.eval v = true →
      ∃ d', d' ∈ S ∧ d'.label.eval v = true ∧ Le d' d) (h : Matched tbl l ctx S) :
    Matched tbl l ctx S' := by
  intro d hd v hv hc
  obtain ⟨d', hd', hdv', hdl'⟩ := hS d v hd hv
  obtain ⟨c, hc', hcv, hcl⟩ := h d' hd' v hdv' hc
  exact ⟨c, hc', hcv, hcl.trans hdl'⟩

theorem matched_append {S1 S2 : List Choice} {l1 l2 : List IChoice} {ctx : Bdd}
    (h1 : Matched tbl l1 ctx S1) (h2 : Matched tbl l2 ctx S2) :
    Matched tbl (l1 ++ l2) ctx (S1 ++ S2) := by
  intro d hd v hv hc
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨c, h, h', h''⟩ := h1 d hd v hv hc
    exact ⟨c, List.mem_append_left _ h, h', h''⟩
  · obtain ⟨c, h, h', h''⟩ := h2 d hd v hv hc
    exact ⟨c, List.mem_append_right _ h, h', h''⟩

/-- The choice with label `l` and no obligations. -/
theorem single_le (l : Bdd) (c : Choice) :
    Le (IChoice.toChoice tbl ⟨l, Key.empty, Key.empty⟩) c := by
  simp only [Le, IChoice.toChoice]
  exact ⟨fun h hh => absurd hh (Key.mem_empty tbl h), fun h hh => absurd hh (Key.mem_empty tbl h)⟩

theorem next_le (a : Nnf) (l : Bdd) :
    Le (IChoice.toChoice tbl ⟨l, Key.empty.add tbl a, Key.empty⟩) ⟨l, [a], []⟩ ∧
      Le ⟨l, [a], []⟩ (IChoice.toChoice tbl ⟨l, Key.empty.add tbl a, Key.empty⟩) := by
  simp only [Le, IChoice.toChoice, Key.mem_add, List.mem_singleton, List.not_mem_nil]
  refine ⟨⟨fun h hh => hh.elim id fun hh => absurd hh (Key.mem_empty tbl h),
    fun h hh => absurd hh (Key.mem_empty tbl h)⟩, ⟨fun _ hh => Or.inl hh, fun _ hh => hh.elim⟩⟩

/-- The `U` step adds the until to both sets. -/
theorem untilAdd_le (f : Nnf) (c : IChoice) (d : Choice) (h : Le (c.toChoice tbl) d) :
    Le (IChoice.toChoice tbl ⟨c.label, c.next.add tbl f, c.pending.add tbl f⟩)
      ⟨d.label, f :: d.next, f :: d.pending⟩ := by
  simp only [Le, IChoice.toChoice, Key.mem_add, List.mem_cons] at *
  exact ⟨fun x hx => hx.elim Or.inl fun hx => Or.inr (h.1 x hx),
    fun x hx => hx.elim Or.inl fun hx => Or.inr (h.2 x hx)⟩

theorem untilAdd_ge (f : Nnf) (c : IChoice) (d : Choice) (h : Le d (c.toChoice tbl)) :
    Le ⟨d.label, f :: d.next, f :: d.pending⟩
      (IChoice.toChoice tbl ⟨c.label, c.next.add tbl f, c.pending.add tbl f⟩) := by
  simp only [Le, IChoice.toChoice, Key.mem_add, List.mem_cons] at *
  exact ⟨fun x hx => hx.elim Or.inl fun hx => Or.inr (h.1 x hx),
    fun x hx => hx.elim Or.inl fun hx => Or.inr (h.2 x hx)⟩

theorem backed_single (l : Bdd) (S : List Choice) (hS : ⟨l, [], []⟩ ∈ S) :
    Backed S (IChoice.toChoice tbl ⟨l, Key.empty, Key.empty⟩) :=
  fun _ hv => ⟨_, hS, hv, ⟨fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil⟩⟩

theorem matched_single (l : Bdd) (ctx : Bdd) :
    Matched tbl [⟨l, Key.empty, Key.empty⟩] ctx [⟨l, [], []⟩] := by
  intro d hd v hv _
  rw [List.mem_singleton] at hd
  subst hd
  exact ⟨_, List.mem_singleton.mpr rfl, hv, single_le tbl _ _⟩

theorem matched_next (a : Nnf) (l ctx : Bdd) :
    Matched tbl [⟨l, Key.empty.add tbl a, Key.empty⟩] ctx [⟨l, [a], []⟩] := by
  intro d hd v hv _
  rw [List.mem_singleton] at hd
  subst hd
  exact ⟨_, List.mem_singleton.mpr rfl, hv, (next_le tbl a l).1⟩

/-- Every choice `fexpand` computes is backed by the choices of `expand`. -/
theorem fexpand_sound (L : NSere → Bool) (ma : Bool) (ctx : Bdd) :
    ∀ ψ c, c ∈ fexpand tbl L ma ctx ψ → Backed (expand L ma ψ) (c.toChoice tbl)
  | .tt, c, hc => by
      have := List.mem_singleton.mp (mem_restrict hc); subst this
      exact backed_single tbl _ _ (List.mem_singleton.mpr rfl)
  | .ff, c, hc => absurd hc List.not_mem_nil
  | .lit p b, c, hc => by
      have := List.mem_singleton.mp (mem_restrict hc); subst this
      exact backed_single tbl _ _ (List.mem_singleton.mpr rfl)
  | .next a, c, hc => by
      have := List.mem_singleton.mp (mem_restrict hc); subst this
      exact fun v hv => ⟨_, List.mem_singleton.mpr rfl, hv, (next_le tbl a .tt).2⟩
  | .and a b, c, hc => by
      have hp : ∀ x, x ∈ cproduct ctx (fexpand tbl L ma ctx a) (fexpand tbl L ma ctx b) →
          Backed (expand L ma (.and a b)) (x.toChoice tbl) := by
        intro x hx
        obtain ⟨c1, h1, c2, h2, rfl⟩ := mem_cproduct hx
        exact backed_conj tbl (fexpand_sound L ma ctx a c1 h1) (fexpand_sound L ma ctx b c2 h2)
      simp only [fexpand] at hc
      split at hc
      · exact hp c hc
      · exact backed_subsume tbl hp c hc
  | .or a b, c, hc => by
      refine backed_subsume tbl (fun x hx => ?_) c hc
      refine backed_mono (S := expand L ma a ++ expand L ma b) (fun d v hd hv => ?_) ?_
      · obtain ⟨d', hd', h1, h2, h3⟩ := mergeChoices_complete v _ d hd hv
        exact ⟨d', by rw [expand_or]; exact hd', h3, by simp [Le, h1, h2]⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact backed_mono (fun d v hd hv => ⟨d, List.mem_append_left _ hd, hv, Le.refl _⟩)
            (fexpand_sound L ma ctx a x hx)
        · exact backed_mono (fun d v hd hv => ⟨d, List.mem_append_right _ hd, hv, Le.refl _⟩)
            (fexpand_sound L ma ctx b x hx)
  | .U a b, c, hc => by
      refine backed_subsume tbl (fun x hx => ?_) c hc
      rcases List.mem_append.mp hx with hx | hx
      · exact backed_mono (fun d v hd hv =>
          ⟨d, (mem_expand_U L ma a b d).mpr (Or.inl hd), hv, Le.refl _⟩)
          (fexpand_sound L ma ctx b x hx)
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
        intro v hv
        obtain ⟨d, hd, hdv, hdl⟩ := fexpand_sound L ma ctx a c' hc' v hv
        exact ⟨⟨d.label, .U a b :: d.next, .U a b :: d.pending⟩,
          (mem_expand_U L ma a b _).mpr (Or.inr ⟨d, hd, rfl⟩), hdv, untilAdd_ge tbl _ c' d hdl⟩
  | .R a b, c, hc => by
      refine backed_subsume tbl (fun x hx => ?_) c hc
      obtain ⟨c1, h1, c2, h2, rfl⟩ := mem_cproduct hx
      refine backed_conj tbl (fexpand_sound L ma ctx b c1 h1) ?_
      rcases List.mem_append.mp h2 with h2 | h2
      · exact backed_mono (fun d v hd hv => ⟨d, List.mem_append_left _ hd, hv, Le.refl _⟩)
          (fexpand_sound L ma ctx a c2 h2)
      · have := List.mem_singleton.mp (mem_restrict h2); subst this
        exact fun v hv => ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), hv,
          (next_le tbl _ .tt).2⟩
  | .econcat m r f, c, hc | .uconcat r f, c, hc | .closure r, c, hc | .nclosure m r, c, hc => by
      refine backed_subsume tbl (fun x hx => ?_) c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (mem_restrict hx)
      exact fun v hv => ⟨d, hd, hv, (IChoice.ofChoice_le tbl d).2⟩

/-- `fexpand` matches every choice of `expand` on the letters of the
context. -/
theorem fexpand_complete (L : NSere → Bool) (ma : Bool) (ctx : Bdd) :
    ∀ ψ, Matched tbl (fexpand tbl L ma ctx ψ) ctx (expand L ma ψ)
  | .tt => matched_restrict tbl (matched_single tbl _ _)
  | .ff => fun _ hd => absurd hd List.not_mem_nil
  | .lit p b => matched_restrict tbl (matched_single tbl _ _)
  | .next a => matched_restrict tbl (matched_next tbl a _ _)
  | .and a b => by
      have hp := matched_cproduct tbl (fexpand_complete L ma ctx a) (fexpand_complete L ma ctx b)
      simp only [fexpand]
      split
      · exact hp
      · exact matched_subsume tbl hp
  | .or a b => by
      refine matched_subsume tbl (matched_mono tbl (fun d v hd hv => ?_)
        (matched_append tbl (fexpand_complete L ma ctx a) (fexpand_complete L ma ctx b)))
      rw [expand_or] at hd
      obtain ⟨r, hr, h1, h2, h3⟩ := mergeChoices_sound v _ d hd hv
      exact ⟨r, hr, h3, by simp [Le, h1, h2]⟩
  | .U a b => by
      refine matched_subsume tbl (matched_append tbl (fexpand_complete L ma ctx b) ?_)
      intro d hd v hv hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      obtain ⟨c, hc', hcv, hcl⟩ := fexpand_complete L ma ctx a e he v hv hc
      exact ⟨_, List.mem_map.mpr ⟨c, hc', rfl⟩, hcv, untilAdd_le tbl _ c e hcl⟩
  | .R a b => matched_subsume tbl (matched_cproduct tbl (fexpand_complete L ma ctx b)
      (matched_append tbl (fexpand_complete L ma ctx a)
        (matched_restrict tbl (matched_next tbl _ _ _))))
  | .econcat m r f | .uconcat r f | .closure r | .nclosure m r => by
      refine matched_subsume tbl (matched_restrict tbl ?_)
      intro d hd v hv _
      exact ⟨_, List.mem_map.mpr ⟨d, hd, rfl⟩, hv, (IChoice.ofChoice_le tbl d).1⟩

/-! ## Successors -/

theorem anyLabel_eval (v : Nat → Bool) : ∀ (l : List IChoice) (b : Bdd),
    (l.foldl (fun (b : Bdd) c => b.or c.label) b).eval v = true ↔
      b.eval v = true ∨ ∃ c, c ∈ l ∧ c.label.eval v = true
  | [], b => by simp
  | c :: cs, b => by
      rw [List.foldl_cons, anyLabel_eval v cs, Bdd.eval_or, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | ⟨c', hc', h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨c, List.mem_cons_self .., h⟩
        · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', h'⟩
      · rintro (h | ⟨c', hc', h'⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hc' with rfl | hc'
          · exact Or.inl (Or.inr h')
          · exact Or.inr ⟨c', hc', h'⟩

theorem anyLabel_of_mem {l : List IChoice} {c : IChoice} (hc : c ∈ l) {v : Nat → Bool}
    (hv : c.label.eval v = true) : (anyLabel l).eval v = true :=
  (anyLabel_eval v l .ff).mpr (Or.inr ⟨c, hc, hv⟩)

/-- The choices computed for the obligations of `l`, multiplied onto
`acc`, are backed for every obligation by a choice of `expand`. -/
theorem succFold_sound (L : NSere → Bool) (ma : Bool) (v : Nat → Bool) :
    ∀ (l : List Nnf) (acc : List IChoice) (done : List Nnf),
      (∀ c, c ∈ acc → c.label.eval v = true → ∀ ψ, ψ ∈ done →
        ∃ ch, ch ∈ expand L ma ψ ∧ ch.label.eval v = true ∧ Le ch (c.toChoice tbl)) →
      ∀ c, c ∈ l.foldl (succStep tbl L ma) acc → c.label.eval v = true →
        ∀ ψ, ψ ∈ done ∨ ψ ∈ l →
          ∃ ch, ch ∈ expand L ma ψ ∧ ch.label.eval v = true ∧ Le ch (c.toChoice tbl)
  | [], acc, done, hacc, c, hc, hv, ψ, hψ => by
      rcases hψ with hψ | hψ
      · exact hacc c hc hv ψ hψ
      · exact absurd hψ List.not_mem_nil
  | φ :: l, acc, done, hacc, c, hc, hv, ψ, hψ => by
      rw [List.foldl_cons] at hc
      refine succFold_sound L ma v l _ (done ++ [φ]) ?_ c hc hv ψ ?_
      · intro k hk hkv ψ' hψ'
        have hx' : ∃ x, x ∈ iproduct acc (fexpand tbl L ma (anyLabel acc) φ) ∧
            x.label.eval v = true ∧ Le (x.toChoice tbl) (k.toChoice tbl) := by
          simp only [succStep] at hk
          split at hk
          · exact ⟨k, hk, hkv, Le.refl _⟩
          · exact subsume_sound tbl _ k hk v hkv
        obtain ⟨x, hx, hxv, hxl⟩ := hx'
        obtain ⟨c1, h1, c2, h2, rfl⟩ := mem_iproduct hx
        rw [IChoice.conj_eval, Bool.and_eq_true] at hxv
        rcases List.mem_append.mp hψ' with hψ' | hψ'
        · obtain ⟨ch, hch, hcv, hcl⟩ := hacc c1 h1 hxv.1 ψ' hψ'
          exact ⟨ch, hch, hcv, (hcl.trans (IChoice.le_conj_left tbl c1 c2)).trans hxl⟩
        · rw [List.mem_singleton] at hψ'
          subst hψ'
          obtain ⟨ch, hch, hcv, hcl⟩ := fexpand_sound tbl L ma _ ψ' c2 h2 v hxv.2
          exact ⟨ch, hch, hcv, (hcl.trans (IChoice.le_conj_right tbl c1 c2)).trans hxl⟩
      · rcases hψ with hψ | hψ
        · exact Or.inl (List.mem_append_left _ hψ)
        · rcases List.mem_cons.mp hψ with rfl | hψ
          · exact Or.inl (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          · exact Or.inr hψ

/-- A property of choices that holds of the greedy choice of every
obligation, is kept by conjunction and by needing fewer obligations, holds
of some computed choice. -/
theorem succFold_complete (L : NSere → Bool) (ma : Bool) (v : Nat → Bool) (Good : Choice → Prop)
    (hconj : ∀ c1 c2, Good c1 → Good c2 → Good (c1.conj c2))
    (hmono : ∀ c d, Le c d → Good d → Good c) :
    ∀ (l : List Nnf) (acc : List IChoice),
      (∃ r, r ∈ acc ∧ r.label.eval v = true ∧ Good (r.toChoice tbl)) →
      (∀ ψ, ψ ∈ l → ∃ ch, ch ∈ expand L ma ψ ∧ ch.label.eval v = true ∧ Good ch) →
      ∃ r, r ∈ l.foldl (succStep tbl L ma) acc ∧ r.label.eval v = true ∧ Good (r.toChoice tbl)
  | [], _, hacc, _ => hacc
  | φ :: l, acc, ⟨r, hr, hv, hg⟩, hall => by
      rw [List.foldl_cons]
      apply succFold_complete L ma v Good hconj hmono l _ _
        (fun ψ hψ => hall ψ (List.mem_cons_of_mem _ hψ))
      obtain ⟨ch, hch, hcv, hcg⟩ := hall φ (List.mem_cons_self ..)
      obtain ⟨e, he, hev, hel⟩ :=
        fexpand_complete tbl L ma (anyLabel acc) φ ch hch v hcv (anyLabel_of_mem hr hv)
      have hrv : (r.conj e).label.eval v = true := by rw [IChoice.conj_eval, hv, hev]; rfl
      have hk' : ∃ k, k ∈ succStep tbl L ma acc φ ∧ k.label.eval v = true ∧
          Le (k.toChoice tbl) ((r.conj e).toChoice tbl) := by
        simp only [succStep]
        split
        · exact ⟨_, conj_mem_iproduct hr he hrv, hrv, Le.refl _⟩
        · exact subsume_complete tbl _ (r.conj e) (conj_mem_iproduct hr he hrv) v hrv
      obtain ⟨k, hk, hkv, hkl⟩ := hk'
      refine ⟨k, hk, hkv, hmono _ _ hkl (hmono _ _ (IChoice.conj_le tbl r e).1 ?_)⟩
      exact hconj _ _ hg (hmono _ _ hel hcg)

end IChoice

/-- The normalisation that `succs` applies to each computed choice. -/
def normChoice (c : Choice) : Choice := ⟨c.label, reduceState c.next, canon c.pending⟩

/-- The computed choices of a state, before normalisation. -/
def succsRaw (L : NSere → Bool) (Y : List Nnf) : List IChoice :=
  Y.foldl (succStep (Y.flatMap cands) L (!hasMarked Y)) [⟨.tt, Key.empty, Key.empty⟩]

theorem succs_eq (L : NSere → Bool) (Y : List Nnf) :
    succs L Y = mergeChoices
      (((succsRaw L Y).map (IChoice.toChoice (Y.flatMap cands))).map normChoice) := by
  simp only [succs, succsRaw, List.map_map]
  rfl

/-- Soundness of `succs`: a successor taken on letter `v` makes, for each
obligation, a choice whose label holds, whose next obligations the
successor covers, and whose postponed untils it postpones. -/
theorem succs_sound (L : NSere → Bool) (Y : List Nnf) (c : Choice) (v : Nat → Bool)
    (hc : c ∈ succs L Y) (hv : c.label.eval v = true) :
    ∀ ψ, ψ ∈ Y → ∃ ch, ch ∈ expand L (!hasMarked Y) ψ ∧ ch.label.eval v = true ∧
      (∀ h, h ∈ ch.next → Cov c.next h) ∧ (∀ u, u ∈ ch.pending → u ∈ c.pending) := by
  rw [succs_eq] at hc
  obtain ⟨r', hr', hn, hp, hrv⟩ := mergeChoices_sound v _ c hc hv
  obtain ⟨r'', hr'', rfl⟩ := List.mem_map.mp hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr''
  intro ψ hψ
  obtain ⟨ch, hch, hcv, hcl⟩ := succFold_sound (Y.flatMap cands) L (!hasMarked Y) v Y _ []
    (fun _ _ _ _ h => absurd h List.not_mem_nil) r hr hrv ψ (Or.inr hψ)
  refine ⟨ch, hch, hcv, fun h hh => ?_, fun u hu => ?_⟩
  · rw [← hn]; exact reduceState_cov _ h (hcl.1 h hh)
  · rw [← hp]; exact (mem_canon u _).mpr (hcl.2 u hu)

end Ltl2tgba
