/-
Module: Proofs — soundness of the tableau

`tableau_sound`: a word accepted by the tableau automaton satisfies the
formula, provided the liveness test is correct.

Along an accepting run every choice the run makes is *valid*: its label
holds, its next obligations are covered by the next state (`Cov`), and its
postponed untils are among the run's postponed untils.  By induction on
formulas, a formula with a valid choice holds:

* `a U b`: the run cannot postpone forever, because the acceptance set of
  `a U b` is visited infinitely often;
* `a R b`, `{r}[]-> f`, `{r}`: induction on the distance to the position
  in question;
* a group of residuals (`byLabel`) matches only where one of its members
  does, so `{r}<>-> f` and `{r}` reduce to a derivative of `r`;
* `{r}<>-> f`, `!{r}`: breakpoints.  Take a state `t1` without marked
  formulas at or after the current position and a later one `t2`.  An
  obligation postponed past `t1` is marked from then on, and a marked
  obligation is still present at `t2`, which has none.
-/

import Ltl2tgba.Proof.Succs
import Ltl2tgba.Proof.SuccsFast
import Ltl2tgba.Proof.Sere

namespace Ltl2tgba

/-! ## Marked formulas -/

theorem Nnf.nowParts_sub_subs : ∀ (g f : Nnf), f ∈ Nnf.nowParts g → f ∈ Nnf.subs g
  | .and a b, f, h => by
      simp only [Nnf.nowParts, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact Nnf.self_mem_subs _
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (Nnf.nowParts_sub_subs a f h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (Nnf.nowParts_sub_subs b f h))
  | .R a b, f, h => by
      simp only [Nnf.nowParts, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nnf.self_mem_subs _
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (Nnf.nowParts_sub_subs b f h))
  | .tt, f, h | .ff, f, h | .lit _ _, f, h | .or _ _, f, h | .next _, f, h | .U _ _, f, h
  | .econcat _ _ _, f, h | .uconcat _ _, f, h | .closure _, f, h | .nclosure _ _, f, h => by
      simp only [Nnf.nowParts, List.mem_singleton] at h
      subst h; exact Nnf.self_mem_subs _

theorem cov_marked {Y : List Nnf} {h : Nnf} (hc : Cov Y h) (hm : h.isMarked = true) :
    hasMarked Y = true := by
  cases hc with
  | tt => simp [Nnf.isMarked] at hm
  | part hg hp =>
      exact List.any_eq_true.mpr ⟨_, hg, List.any_eq_true.mpr
        ⟨h, Nnf.nowParts_sub_subs _ _ hp, hm⟩⟩
  | and => simp [Nnf.isMarked] at hm

theorem hasSereEv_of_mem {ψ f : Nnf} (hf : f ∈ Nnf.subs ψ) (h : f.isSereEv = true) :
    hasSereEv ψ = true :=
  List.any_eq_true.mpr ⟨f, hf, h⟩

/-! ## Products over derivatives -/

/-- A fold of products over a list, as `expand` builds for `{r}[]-> f` and
`!{r}`. -/
theorem foldProd_sound {α : Type} (alt : α → List Choice) (V : Choice → Prop)
    (hV : ∀ c1 c2, V (c1.conj c2) → V c1 ∧ V c2) :
    ∀ (xs : List α) (acc : List Choice) (ch : Choice),
      ch ∈ xs.foldl (fun acc x => product acc (alt x)) acc → V ch →
      (∃ c, c ∈ acc ∧ V c) ∧ ∀ x, x ∈ xs → ∃ a, a ∈ alt x ∧ V a
  | [], acc, ch, h, hv => ⟨⟨ch, h, hv⟩, fun _ h => absurd h List.not_mem_nil⟩
  | y :: xs, acc, ch, h, hv => by
      rw [List.foldl_cons] at h
      obtain ⟨⟨c, hc, hvc⟩, hall⟩ := foldProd_sound alt V hV xs _ ch h hv
      obtain ⟨c1, h1, c2, h2, rfl, _⟩ := (mem_product _ _ _).mp hc
      refine ⟨⟨c1, h1, (hV c1 c2 hvc).1⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨c2, h2, (hV c1 c2 hvc).2⟩
      · exact hall x hx

/-! ## Extending prefixes -/

section PExt

variable (w : IWord)

/-- The segment of `w` from `k` to `K` extends to a finite word matching
`r`. -/
def PExt (k K : Nat) (r : NSere) : Prop :=
  ∃ w' j, IAgreeOn w w' k K ∧ K < j ∧ NSSat w' k j r

variable {w}

theorem ext_of_live {r : NSere} {x : Bdd × NSere} {k : Nat} (hx : x ∈ r.pd)
    (hv : x.1.eval (w k) = true) (hl : Live x.2) : PExt w k k r := by
  obtain ⟨w0, i0, j0, h0⟩ := hl
  let w' : IWord := fun m => if m ≤ k then w m else w0 (i0 + (m - (k + 1)))
  have h' : NSSat w' (k + 1) (k + 1 + (j0 - i0)) x.2 :=
    NSSat.transport x.2 w0 w' i0 j0 (k + 1) (fun m _ => by
      simp only [w', show ¬ (k + 1 + m ≤ k) by omega, ite_false]
      congr 1; omega) h0
  refine ⟨w', k + 1 + (j0 - i0), fun m h1 h2 => by simp [w', h2], by omega,
    pd_sound w' r x k _ hx (by simp [w', hv]) h'⟩

theorem ext_step {r : NSere} {x : Bdd × NSere} {k K : Nat} (hx : x ∈ r.pd)
    (hv : x.1.eval (w k) = true) (he : PExt w (k + 1) K x.2) : PExt w k K r := by
  obtain ⟨w', j, hag, hKj, hm⟩ := he
  let w'' : IWord := fun m => if m = k then w k else w' m
  have hm' : NSSat w'' (k + 1) j x.2 :=
    NSSat.congr x.2 w' w'' (k + 1) j (fun m hm _ => by simp [w'', show m ≠ k by omega]) hm
  refine ⟨w'', j, fun m h1 h2 => ?_, hKj, pd_sound w'' r x k j hx (by simp [w'', hv]) hm'⟩
  by_cases hmk : m = k
  · subst hmk; simp [w'']
  · simp only [w'', hmk, ite_false]; exact hag m (by omega) h2

theorem ext_mono {r : NSere} {k K K' : Nat} (he : PExt w k K r) (hK : K' ≤ K) : PExt w k K' r := by
  obtain ⟨w', j, hag, hKj, hm⟩ := he
  exact ⟨w', j, fun m h1 h2 => hag m h1 (by omega), by omega, hm⟩

theorem ext_inv {r : NSere} {k K : Nat} (hkK : k ≤ K) (he : PExt w k K r) :
    ∃ x, x ∈ r.pd ∧ x.1.eval (w k) = true ∧ Live x.2 ∧ (k + 1 ≤ K → PExt w (k + 1) K x.2) := by
  obtain ⟨w', j, hag, hKj, hm⟩ := he
  obtain ⟨x, hx, hv, hrest⟩ := pd_complete w' r k j hm (by omega)
  rw [hag k (Nat.le_refl _) hkK] at hv
  exact ⟨x, hx, hv, ⟨w', k + 1, j, hrest⟩,
    fun h => ⟨w', j, fun m h1 h2 => hag m (by omega) h2, hKj, hrest⟩⟩

theorem le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (b : Nat), b ≤ l.foldl (fun acc x => max acc (f x)) b ∧
      ∀ x, x ∈ l → f x ≤ l.foldl (fun acc x => max acc (f x)) b
  | [], b => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | y :: l, b => by
      obtain ⟨h1, h2⟩ := le_foldl_max f l (max b (f y))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 x hx

/-- `!{r}` holds when every enabled derivative is non-empty-word-free and
dead or itself satisfies `!{r'}` one position later. -/
theorem nclosure_combine (k : Nat) (r : NSere)
    (h : ∀ x, x ∈ r.pd → x.1.eval (w k) = true →
      x.2.nullable = false ∧ (¬ Live x.2 ∨ ¬ NClosureSat w (k + 1) x.2)) :
    ¬ NClosureSat w k r := by
  classical
  rintro (⟨k'', hk'', hm⟩ | hext)
  · obtain ⟨x, hx, hv, hrest⟩ := pd_complete w r k (k'' + 1) hm (by omega)
    obtain ⟨hn, hd⟩ := h x hx hv
    by_cases hkk : k'' = k
    · subst hkk
      rw [(nullable_iff w (k'' + 1) x.2).mpr hrest] at hn; cases hn
    · rcases hd with hd | hd
      · exact hd ⟨w, k + 1, k'' + 1, hrest⟩
      · exact hd (Or.inl ⟨k'', by omega, hrest⟩)
  · -- a bound beyond which no enabled derivative extends
    let Kx : Bdd × NSere → Nat := fun x =>
      if hx : ∃ K, k + 1 ≤ K ∧ ¬ PExt w (k + 1) K x.2 then Classical.choose hx else k + 1
    let K := r.pd.foldl (fun acc x => max acc (Kx x)) (k + 1)
    have hK := le_foldl_max Kx r.pd (k + 1)
    obtain ⟨x, hx, hv, hl, hnext⟩ := ext_inv (by omega) (hext K (by omega))
    obtain ⟨_, hd⟩ := h x hx hv
    rcases hd with hd | hd
    · exact hd hl
    · have hex : ∃ K, k + 1 ≤ K ∧ ¬ PExt w (k + 1) K x.2 := by
        refine Classical.byContradiction fun hn => hd (Or.inr fun K' hK' => ?_)
        exact Classical.byContradiction fun he => hn ⟨K', hK', he⟩
      have hspec := Classical.choose_spec hex
      have hKx : Kx x = Classical.choose hex := by simp only [Kx, hex, dite_true]
      have := hK.2 x hx
      rw [hKx] at this
      exact hspec.2 (ext_mono (hnext (by omega)) this)

end PExt

/-! ## Derivatives grouped by label -/

theorem byLabel_mem {ys : List (Bdd × NSere)} {y : Bdd × NSere} (hy : y ∈ byLabel ys) :
    ∃ x, x ∈ ys ∧ x.1 = y.1 := by
  simp only [byLabel, List.mem_map] at hy
  obtain ⟨l, hl, rfl⟩ := hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
  exact ⟨x, hx, rfl⟩

/-- A match of a group is a match of one of its residuals. -/
theorem byLabel_sound {ys : List (Bdd × NSere)} {y : Bdd × NSere} (hy : y ∈ byLabel ys)
    {w : IWord} {i j : Nat} (hm : NSSat w i j y.2) :
    ∃ x, x ∈ ys ∧ x.1 = y.1 ∧ NSSat w i j x.2 := by
  simp only [byLabel, List.mem_map] at hy
  obtain ⟨l, _, rfl⟩ := hy
  obtain ⟨z, hz, hmz⟩ := (NSSat_orList _ _ _ _).mp hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((mem_dedup _ _).mp hz)
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  exact ⟨x, hx.1, hx.2, hmz⟩

/-- Every residual belongs to the group of its label. -/
theorem byLabel_complete {ys : List (Bdd × NSere)} {x : Bdd × NSere} (hx : x ∈ ys) :
    ∃ y, y ∈ byLabel ys ∧ y.1 = x.1 ∧ ∀ (w : IWord) i j, NSSat w i j x.2 → NSSat w i j y.2 := by
  refine ⟨_, List.mem_map.mpr ⟨x.1, List.mem_eraseDups.mpr (List.mem_map_of_mem hx), rfl⟩,
    rfl, fun w i j hm => (NSSat_orList _ _ _ _).mpr ⟨x.2, (mem_dedup _ _).mpr ?_, hm⟩⟩
  exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩

/-! ## Soundness -/

section Soundness

variable {w : IWord} {Y P : Nat → List Nnf} {L : NSere → Bool}

/-- `{r}<>-> g` at `k`. -/
def ESem (w : IWord) (g : Nnf) (k : Nat) (r : NSere) : Prop :=
  ∃ k', k ≤ k' ∧ NSSat w k (k' + 1) r ∧ Nnf.Sat w k' g

theorem econcat_step (g : Nnf)
    (hg : ∀ i ch, ch ∈ expand L (!hasMarked (Y i)) g → Valid w Y P i ch → Nnf.Sat w i g)
    {k : Nat} {mm : Bool} {r : NSere} {ch : Choice}
    (hch : ch ∈ expand L (!hasMarked (Y k)) (.econcat mm r g)) (hv : Valid w Y P k ch) :
    ESem w g k r ∨ ∃ r', Cov (Y (k + 1)) (.econcat (mm || !hasMarked (Y k)) r' g) ∧
      (ESem w g (k + 1) r' → ESem w g k r) := by
  simp only [expand, List.mem_append, List.mem_flatMap, List.mem_map] at hch
  rcases hch with ⟨x, hx, hch⟩ | ⟨y, hy, rfl⟩
  · split at hch
    · rename_i hn
      obtain ⟨c1, h1, c2, h2, rfl, _⟩ := (mem_product _ _ _).mp hch
      simp only [List.mem_singleton] at h1
      subst h1
      have hv' := valid_conj hv
      have hgk := hg k c2 h2 hv'.2
      refine Or.inl ⟨k, Nat.le_refl _, pd_sound w r x k (k + 1) hx hv'.1.1 ?_, hgk⟩
      exact (nullable_iff w (k + 1) x.2).mp hn
    · exact absurd hch List.not_mem_nil
  · refine Or.inr ⟨_, hv.2.1 _ (List.mem_singleton.mpr rfl), ?_⟩
    rintro ⟨k', hk', hmt, hgk⟩
    obtain ⟨x, hx, hxl, hmx⟩ := byLabel_sound hy hmt
    have hev : x.1.eval (w k) = true := by rw [hxl]; exact hv.1
    exact ⟨k', by omega, pd_sound w r x k (k' + 1) (List.mem_filter.mp hx).1 hev hmx, hgk⟩

theorem econcat_sound (HV : RunValid w Y P L)
    (hBP : InfinitelyOften (fun i => hasMarked (Y i) = false)) (g : Nnf)
    (hg : ∀ i ch, ch ∈ expand L (!hasMarked (Y i)) g → Valid w Y P i ch → Nnf.Sat w i g)
    (mm : Bool) (r : NSere) (i : Nat) (ch : Choice)
    (hch : ch ∈ expand L (!hasMarked (Y i)) (.econcat mm r g)) (hv : Valid w Y P i ch) :
    ESem w g i r := by
  obtain ⟨t1, ht1, hb1⟩ := hBP i
  obtain ⟨t2, ht2, hb2⟩ := hBP (t1 + 1)
  have marked : ∀ d k r', k + d = t2 → Cov (Y k) (.econcat true r' g) → ESem w g k r' := by
    intro d
    induction d with
    | zero =>
        intro k r' hk hc
        rw [Nat.add_zero] at hk; subst hk
        rw [cov_marked hc rfl] at hb2; cases hb2
    | succ d ih =>
        intro k r' hk hc
        obtain ⟨c, hc', hvc⟩ := cov_valid HV hc
        rcases econcat_step g hg hc' hvc with h | ⟨r'', hcov, himp⟩
        · exact h
        · simp only [Bool.true_or] at hcov
          exact himp (ih (k + 1) r'' (by omega) hcov)
  have unmarked : ∀ d k r', k + d = t1 → Cov (Y k) (.econcat false r' g) → ESem w g k r' := by
    intro d
    induction d with
    | zero =>
        intro k r' hk hc
        rw [Nat.add_zero] at hk; subst hk
        obtain ⟨c, hc', hvc⟩ := cov_valid HV hc
        rcases econcat_step g hg hc' hvc with h | ⟨r'', hcov, himp⟩
        · exact h
        · rw [hb1] at hcov
          exact himp (marked (t2 - (k + 1)) (k + 1) r'' (by omega) hcov)
    | succ d ih =>
        intro k r' hk hc
        obtain ⟨c, hc', hvc⟩ := cov_valid HV hc
        rcases econcat_step g hg hc' hvc with h | ⟨r'', hcov, himp⟩
        · exact h
        · cases hm : hasMarked (Y k)
          · rw [hm] at hcov
            exact himp (marked (t2 - (k + 1)) (k + 1) r'' (by omega) hcov)
          · rw [hm] at hcov
            exact himp (ih (k + 1) r'' (by omega) hcov)
  rcases econcat_step g hg hch hv with h | ⟨r'', hcov, himp⟩
  · exact h
  · cases hflag : (mm || !hasMarked (Y i))
    · rw [hflag] at hcov
      have hm : hasMarked (Y i) = true := by
        cases h' : hasMarked (Y i)
        · rw [h'] at hflag; simp at hflag
        · rfl
      have : i ≠ t1 := fun he => by rw [← he, hm] at hb1; cases hb1
      exact himp (unmarked (t1 - (i + 1)) (i + 1) r'' (by omega) hcov)
    · rw [hflag] at hcov
      exact himp (marked (t2 - (i + 1)) (i + 1) r'' (by omega) hcov)

theorem nclosure_step (hL : ∀ r, L r = true ↔ Live r) {k : Nat} {mm : Bool} {r : NSere}
    {ch : Choice} (hch : ch ∈ expand L (!hasMarked (Y k)) (.nclosure mm r))
    (hv : Valid w Y P k ch) :
    ∀ x, x ∈ r.pd → x.1.eval (w k) = true → x.2.nullable = false ∧
      (¬ Live x.2 ∨ Cov (Y (k + 1)) (.nclosure (mm || !hasMarked (Y k)) x.2)) := by
  simp only [expand] at hch
  obtain ⟨_, hall⟩ := foldProd_sound _ (Valid w Y P k) (fun _ _ h => valid_conj h) r.pd _ ch hch hv
  intro x hx hev
  obtain ⟨a, ha, hva⟩ := hall x hx
  rcases List.mem_cons.mp ha with rfl | ha
  · have := hva.1
    simp only [Bdd.eval_not, hev] at this
    cases this
  · split at ha
    · exact absurd ha List.not_mem_nil
    · rename_i hn
      refine ⟨by simpa using hn, ?_⟩
      split at ha
      · simp only [List.mem_singleton] at ha
        subst ha
        exact Or.inr (hva.2.1 _ (List.mem_singleton.mpr rfl))
      · rename_i hl
        simp only [Bool.not_eq_true] at hl
        exact Or.inl fun hlive => by rw [(hL x.2).mpr hlive] at hl; cases hl

theorem nclosure_sound (HV : RunValid w Y P L) (hL : ∀ r, L r = true ↔ Live r)
    (hBP : InfinitelyOften (fun i => hasMarked (Y i) = false))
    (mm : Bool) (r : NSere) (i : Nat) (ch : Choice)
    (hch : ch ∈ expand L (!hasMarked (Y i)) (.nclosure mm r)) (hv : Valid w Y P i ch) :
    ¬ NClosureSat w i r := by
  obtain ⟨t1, ht1, hb1⟩ := hBP i
  obtain ⟨t2, ht2, hb2⟩ := hBP (t1 + 1)
  have marked : ∀ d k r', k + d = t2 → Cov (Y k) (.nclosure true r') → ¬ NClosureSat w k r' := by
    intro d
    induction d with
    | zero =>
        intro k r' hk hc
        rw [Nat.add_zero] at hk; subst hk
        rw [cov_marked hc rfl] at hb2; cases hb2
    | succ d ih =>
        intro k r' hk hc
        obtain ⟨c, hc', hvc⟩ := cov_valid HV hc
        refine nclosure_combine k r' fun x hx hev => ?_
        obtain ⟨hn, hd⟩ := nclosure_step hL hc' hvc x hx hev
        refine ⟨hn, ?_⟩
        rcases hd with hd | hd
        · exact Or.inl hd
        · simp only [Bool.true_or] at hd
          exact Or.inr (ih (k + 1) x.2 (by omega) hd)
  have unmarked : ∀ d k r', k + d = t1 → Cov (Y k) (.nclosure false r') →
      ¬ NClosureSat w k r' := by
    intro d
    induction d with
    | zero =>
        intro k r' hk hc
        rw [Nat.add_zero] at hk; subst hk
        obtain ⟨c, hc', hvc⟩ := cov_valid HV hc
        refine nclosure_combine k r' fun x hx hev => ?_
        obtain ⟨hn, hd⟩ := nclosure_step hL hc' hvc x hx hev
        refine ⟨hn, ?_⟩
        rcases hd with hd | hd
        · exact Or.inl hd
        · rw [hb1] at hd
          exact Or.inr (marked (t2 - (k + 1)) (k + 1) x.2 (by omega) hd)
    | succ d ih =>
        intro k r' hk hc
        obtain ⟨c, hc', hvc⟩ := cov_valid HV hc
        refine nclosure_combine k r' fun x hx hev => ?_
        obtain ⟨hn, hd⟩ := nclosure_step hL hc' hvc x hx hev
        refine ⟨hn, ?_⟩
        rcases hd with hd | hd
        · exact Or.inl hd
        · cases hm : hasMarked (Y k)
          · rw [hm] at hd
            exact Or.inr (marked (t2 - (k + 1)) (k + 1) x.2 (by omega) hd)
          · rw [hm] at hd
            exact Or.inr (ih (k + 1) x.2 (by omega) hd)
  refine nclosure_combine i r fun x hx hev => ?_
  obtain ⟨hn, hd⟩ := nclosure_step hL hch hv x hx hev
  refine ⟨hn, ?_⟩
  rcases hd with hd | hd
  · exact Or.inl hd
  · cases hflag : (mm || !hasMarked (Y i))
    · rw [hflag] at hd
      have hm : hasMarked (Y i) = true := by
        cases h' : hasMarked (Y i)
        · rw [h'] at hflag; simp at hflag
        · rfl
      have : i ≠ t1 := fun he => by rw [← he, hm] at hb1; cases hb1
      exact Or.inr (unmarked (t1 - (i + 1)) (i + 1) x.2 (by omega) hd)
    · rw [hflag] at hd
      exact Or.inr (marked (t2 - (i + 1)) (i + 1) x.2 (by omega) hd)

theorem uconcat_step (hL : ∀ r, L r = true ↔ Live r) (g : Nnf)
    (hg : ∀ i ch, ch ∈ expand L (!hasMarked (Y i)) g → Valid w Y P i ch → Nnf.Sat w i g)
    {k : Nat} {r : NSere} {ch : Choice}
    (hch : ch ∈ expand L (!hasMarked (Y k)) (.uconcat r g)) (hv : Valid w Y P k ch) :
    ∀ x, x ∈ r.pd → x.1.eval (w k) = true →
      (Live x.2 → Cov (Y (k + 1)) (.uconcat x.2 g)) ∧ (x.2.nullable = true → Nnf.Sat w k g) := by
  simp only [expand] at hch
  obtain ⟨_, hall⟩ := foldProd_sound _ (Valid w Y P k) (fun _ _ h => valid_conj h) r.pd _ ch hch hv
  intro x hx hev
  obtain ⟨a, ha, hva⟩ := hall x hx
  rcases List.mem_cons.mp ha with rfl | ha
  · have := hva.1
    simp only [Bdd.eval_not, hev] at this
    cases this
  · obtain ⟨c1, h1, c2, h2, rfl, _⟩ := (mem_product _ _ _).mp ha
    simp only [List.mem_singleton] at h1
    subst h1
    have hv' := valid_conj hva
    refine ⟨fun hl => ?_, fun hn => ?_⟩
    · have hl' := (hL x.2).mpr hl
      exact hv'.1.2.1 _ (by simp [hl'])
    · simp only [hn, ite_true] at h2
      exact hg k c2 h2 hv'.2

theorem uconcat_sound (HV : RunValid w Y P L) (hL : ∀ r, L r = true ↔ Live r) (g : Nnf)
    (hg : ∀ i ch, ch ∈ expand L (!hasMarked (Y i)) g → Valid w Y P i ch → Nnf.Sat w i g)
    (r : NSere) (i : Nat) (ch : Choice)
    (hch : ch ∈ expand L (!hasMarked (Y i)) (.uconcat r g)) (hv : Valid w Y P i ch) :
    ∀ k, i ≤ k → NSSat w i (k + 1) r → Nnf.Sat w k g := by
  have key : ∀ d k r' (c : Choice), c ∈ expand L (!hasMarked (Y k)) (.uconcat r' g) →
      Valid w Y P k c → NSSat w k (k + d + 1) r' → Nnf.Sat w (k + d) g := by
    intro d
    induction d with
    | zero =>
        intro k r' c hc hvc hm
        obtain ⟨x, hx, hev, hrest⟩ := pd_complete w r' k (k + 0 + 1) hm (by omega)
        exact (uconcat_step hL g hg hc hvc x hx hev).2 ((nullable_iff w (k + 1) x.2).mpr hrest)
    | succ d ih =>
        intro k r' c hc hvc hm
        obtain ⟨x, hx, hev, hrest⟩ := pd_complete w r' k (k + (d + 1) + 1) hm (by omega)
        have hcov := (uconcat_step hL g hg hc hvc x hx hev).1 ⟨w, _, _, hrest⟩
        obtain ⟨c', hc', hvc'⟩ := cov_valid HV hcov
        have := ih (k + 1) x.2 c' hc' hvc' (by rwa [show k + 1 + d + 1 = k + (d + 1) + 1 by omega])
        rwa [show k + 1 + d = k + (d + 1) by omega] at this
  intro k hk hm
  have := key (k - i) i r ch hch hv (by rwa [show i + (k - i) + 1 = k + 1 by omega])
  rwa [show i + (k - i) = k by omega] at this

theorem closure_sound (HV : RunValid w Y P L) (hL : ∀ r, L r = true ↔ Live r)
    (r : NSere) (i : Nat) (ch : Choice)
    (hch : ch ∈ expand L (!hasMarked (Y i)) (.closure r)) (hv : Valid w Y P i ch) :
    NClosureSat w i r := by
  classical
  have step : ∀ k r' (c : Choice), c ∈ expand L (!hasMarked (Y k)) (.closure r') →
      Valid w Y P k c → ∃ x, x ∈ r'.pd ∧ x.1.eval (w k) = true ∧
        (x.2.nullable = true ∨ (Live x.2 ∧ ∃ r'', Cov (Y (k + 1)) (.closure r'') ∧
          ∀ (w' : IWord) i j, NSSat w' i j r'' →
            ∃ x', x' ∈ r'.pd ∧ x'.1 = x.1 ∧ NSSat w' i j x'.2)) := by
    intro k r' c hc hvc
    simp only [expand, List.mem_append, List.mem_filterMap, List.mem_map] at hc
    rcases hc with ⟨x, hx, he⟩ | ⟨y, hy, rfl⟩
    · split at he
      · rename_i hn; cases he; exact ⟨x, hx, hvc.1, Or.inl hn⟩
      · cases he
    · obtain ⟨x, hx, hxl⟩ := byLabel_mem hy
      have hx' := List.mem_filter.mp hx
      simp only [Bool.and_eq_true] at hx'
      refine ⟨x, hx'.1, by rw [hxl]; exact hvc.1, Or.inr ⟨(hL x.2).mp hx'.2.2, _,
        hvc.2.1 _ (List.mem_singleton.mpr rfl), fun w' i j hm => ?_⟩⟩
      obtain ⟨x', hx'', hl', hm'⟩ := byLabel_sound hy hm
      exact ⟨x', (List.mem_filter.mp hx'').1, by rw [hl', hxl], hm'⟩
  have key : ∀ d k r' (c : Choice), c ∈ expand L (!hasMarked (Y k)) (.closure r') →
      Valid w Y P k c → (∃ k'', k ≤ k'' ∧ k'' ≤ k + d ∧ NSSat w k (k'' + 1) r') ∨
        PExt w k (k + d) r' := by
    intro d
    induction d with
    | zero =>
        intro k r' c hc hvc
        obtain ⟨x, hx, hev, hn | ⟨hl, _⟩⟩ := step k r' c hc hvc
        · exact Or.inl ⟨k, Nat.le_refl _, by omega,
            pd_sound w r' x k (k + 1) hx hev ((nullable_iff w (k + 1) x.2).mp hn)⟩
        · exact Or.inr (ext_of_live hx hev hl)
    | succ d ih =>
        intro k r' c hc hvc
        obtain ⟨x, hx, hev, hn | ⟨_, r'', hcov, hback⟩⟩ := step k r' c hc hvc
        · exact Or.inl ⟨k, Nat.le_refl _, by omega,
            pd_sound w r' x k (k + 1) hx hev ((nullable_iff w (k + 1) x.2).mp hn)⟩
        · obtain ⟨c', hc', hvc'⟩ := cov_valid HV hcov
          rcases ih (k + 1) r'' c' hc' hvc' with ⟨k'', h1, h2, hm⟩ | ⟨w', j, hag, hKj, hm⟩
          · obtain ⟨x', hx', hl', hm'⟩ := hback w _ _ hm
            exact Or.inl ⟨k'', by omega, by omega,
              pd_sound w r' x' k (k'' + 1) hx' (by rw [hl']; exact hev) hm'⟩
          · obtain ⟨x', hx', hl', hm'⟩ := hback w' _ _ hm
            exact Or.inr (by
              have := ext_step hx' (by rw [hl']; exact hev) ⟨w', j, hag, hKj, hm'⟩
              rwa [show k + 1 + d = k + (d + 1) by omega] at this)
  by_cases hm : ∃ k, i ≤ k ∧ NSSat w i (k + 1) r
  · exact Or.inl hm
  · refine Or.inr fun K hK => ?_
    rcases key (K - i) i r ch hch hv with ⟨k'', h1, _, hk⟩ | he
    · exact absurd ⟨k'', h1, hk⟩ hm
    · rwa [show i + (K - i) = K by omega] at he

/-- A formula with a valid choice holds, on a run that postpones no until
of `ψ` forever and, when `ψ` has eventualities over SEREs, passes states
without marked formulas infinitely often. -/
theorem valid_sat (HV : RunValid w Y P L) (hL : ∀ r, L r = true ↔ Live r) (ψ : Nnf)
    (hacc : ∀ u, u ∈ Nnf.subs ψ → u.isUntil = true → InfinitelyOften (fun i => u ∉ P i))
    (hBP : hasSereEv ψ = true → InfinitelyOften (fun i => hasMarked (Y i) = false)) :
    ∀ f, f ∈ Nnf.subs ψ → ∀ i ch, ch ∈ expand L (!hasMarked (Y i)) f → Valid w Y P i ch →
      Nnf.Sat w i f := by
  intro f
  induction f with
  | tt => intros; trivial
  | ff => intro _ i ch hch; simp [expand] at hch
  | lit p b =>
      intro _ i ch hch hv
      simp only [expand, List.mem_singleton] at hch
      subst hch
      have := hv.1
      simp only [Bdd.eval_lit, beq_iff_eq] at this
      exact this
  | and a b iha ihb =>
      intro hs i ch hch hv
      have hab := Nnf.mem_subs_left (Or.inl hs)
      obtain ⟨c1, h1, c2, h2, rfl, _⟩ := (mem_product _ _ _).mp hch
      exact ⟨iha hab.1 i c1 h1 (valid_conj hv).1, ihb hab.2 i c2 h2 (valid_conj hv).2⟩
  | or a b iha ihb =>
      intro hs i ch hch hv
      have hab := Nnf.mem_subs_left (Or.inr (Or.inl hs))
      obtain ⟨r, hr, hn, hp, hrv⟩ := mem_expand_or_sound L _ a b (w i) ch hch hv.1
      have hvr : Valid w Y P i r :=
        ⟨hrv, fun h hh => hv.2.1 h (hn ▸ hh), fun u hu => hv.2.2 u (hp ▸ hu)⟩
      rcases hr with h | h
      · exact Or.inl (iha hab.1 i r h hvr)
      · exact Or.inr (ihb hab.2 i r h hvr)
  | next a ih =>
      intro hs i ch hch hv
      have ha : a ∈ Nnf.subs ψ := Nnf.subs_trans ψ _ a hs (by simp [Nnf.subs, Nnf.self_mem_subs])
      simp only [expand, List.mem_singleton] at hch
      subst hch
      obtain ⟨ch', hch', hv'⟩ := cov_valid HV (hv.2.1 a (List.mem_singleton.mpr rfl))
      exact ih ha (i + 1) ch' hch' hv'
  | U a b iha ihb =>
      intro hs i ch hch hv
      have hab := Nnf.mem_subs_left (Or.inr (Or.inr (Or.inl hs)))
      have key : ∀ m i, .U a b ∉ P (i + m) →
          (∃ ch, ch ∈ expand L (!hasMarked (Y i)) (.U a b) ∧ Valid w Y P i ch) →
          Nnf.Sat w i (.U a b) := by
        intro m
        induction m with
        | zero =>
            intro i hnp ⟨ch, hch, hv⟩
            rcases (mem_expand_U L _ a b ch).mp hch with h | ⟨c, hc, rfl⟩
            · exact ⟨i, Nat.le_refl _, ihb hab.2 i ch h hv,
                fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
            · exact absurd (hv.2.2 _ (List.mem_cons_self ..)) hnp
        | succ m ihm =>
            intro i hnp ⟨ch, hch, hv⟩
            rcases (mem_expand_U L _ a b ch).mp hch with h | ⟨c, hc, rfl⟩
            · exact ⟨i, Nat.le_refl _, ihb hab.2 i ch h hv,
                fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
            · have hva : Valid w Y P i c :=
                ⟨hv.1, fun h hh => hv.2.1 h (List.mem_cons_of_mem _ hh),
                 fun u hu => hv.2.2 u (List.mem_cons_of_mem _ hu)⟩
              have hsa := iha hab.1 i c hc hva
              have hnext := cov_valid HV (hv.2.1 _ (List.mem_cons_self ..))
              have := ihm (i + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc]) hnext
              exact until_step hsa this
      obtain ⟨m', hm', hnp⟩ := hacc _ hs rfl i
      exact key (m' - i) i (by rwa [Nat.add_sub_cancel' hm']) ⟨ch, hch, hv⟩
  | R a b iha ihb =>
      intro hs i ch hch hv
      have hab := Nnf.mem_subs_left (Or.inr (Or.inr (Or.inr hs)))
      have key : ∀ m i, (∃ ch, ch ∈ expand L (!hasMarked (Y i)) (.R a b) ∧ Valid w Y P i ch) →
          Nnf.Sat w (i + m) b ∨ ∃ k, i ≤ k ∧ k < i + m ∧ Nnf.Sat w k a := by
        intro m
        induction m with
        | zero =>
            intro i ⟨ch, hch, hv⟩
            obtain ⟨c1, h1, c2, _, rfl, _⟩ := (mem_product _ _ _).mp hch
            exact Or.inl (ihb hab.2 i c1 h1 (valid_conj hv).1)
        | succ m ihm =>
            intro i ⟨ch, hch, hv⟩
            obtain ⟨c1, _, c2, h2, rfl, _⟩ := (mem_product _ _ _).mp hch
            have hv2 := (valid_conj hv).2
            rcases List.mem_append.mp h2 with h2 | h2
            · exact Or.inr ⟨i, Nat.le_refl _, by omega, iha hab.1 i c2 h2 hv2⟩
            · simp only [List.mem_singleton] at h2
              subst h2
              have hnext := cov_valid HV (hv2.2.1 _ (List.mem_singleton.mpr rfl))
              rcases ihm (i + 1) hnext with h | ⟨k, hk1, hk2, hk⟩
              · exact Or.inl (by rwa [Nat.add_right_comm, Nat.add_assoc] at h)
              · exact Or.inr ⟨k, by omega, by omega, hk⟩
      intro j hj
      have := key (j - i) i ⟨ch, hch, hv⟩
      rwa [Nat.add_sub_cancel' hj] at this
  | econcat mm r g ih =>
      intro hs i ch hch hv
      have hg : g ∈ Nnf.subs ψ :=
        Nnf.subs_trans ψ _ g hs (by simp [Nnf.subs, Nnf.self_mem_subs])
      exact econcat_sound HV (hBP (hasSereEv_of_mem hs rfl)) g
        (fun i ch hch hv => ih hg i ch hch hv) mm r i ch hch hv
  | uconcat r g ih =>
      intro hs i ch hch hv
      have hg : g ∈ Nnf.subs ψ :=
        Nnf.subs_trans ψ _ g hs (by simp [Nnf.subs, Nnf.self_mem_subs])
      exact uconcat_sound HV hL g (fun i ch hch hv => ih hg i ch hch hv) r i ch hch hv
  | closure r =>
      intro _ i ch hch hv
      exact closure_sound HV hL r i ch hch hv
  | nclosure mm r =>
      intro hs i ch hch hv
      exact nclosure_sound HV hL (hBP (hasSereEv_of_mem hs rfl)) mm r i ch hch hv

end Soundness

/-! ## Acceptance marks -/

theorem mem_choiceMarks (accs : List Nnf) (bp : Bool) (c : Choice) (j : Nat) :
    j ∈ choiceMarks accs bp c ↔ j ∈ marksOf accs c.pending ∨
      (bp = true ∧ hasMarked c.next = false ∧ j = accs.length) := by
  unfold choiceMarks
  rw [List.mem_append]
  apply or_congr Iff.rfl
  cases bp <;> cases hm : hasMarked c.next <;> simp [eq_comm]

theorem marksOf_lt (accs pending : List Nnf) (j : Nat) (h : j ∈ marksOf accs pending) :
    j < accs.length := by
  simp only [marksOf, List.mem_filter, List.mem_range] at h
  exact h.1

/-! ## The tableau automaton -/

/-- Soundness: a word accepted by the tableau satisfies the formula. -/
theorem tableau_sound (L : NSere → Bool) (hL : ∀ r, L r = true ↔ Live r) (ψ : Nnf)
    (w : IWord) (h : (tableauSAut L ψ (untilsOf ψ) (hasSereEv ψ)).Accepts w) :
    Nnf.Sat w 0 ψ := by
  obtain ⟨s, e, ⟨h0, hrun⟩, hacc⟩ := h
  have hc : ∀ i, ∃ c, c ∈ succs L (s i) ∧
      e i = (c.next, c.label, choiceMarks (untilsOf ψ) (hasSereEv ψ) c) := by
    intro i
    obtain ⟨hm, _, _⟩ := hrun i
    simp only [tableauSAut, succsFast_eq] at hm
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
    exact ⟨c, hc, he.symm⟩
  let C : Nat → Choice := fun i => Classical.choose (hc i)
  have hC : ∀ i, C i ∈ succs L (s i) ∧
      e i = ((C i).next, (C i).label, choiceMarks (untilsOf ψ) (hasSereEv ψ) (C i)) :=
    fun i => Classical.choose_spec (hc i)
  let P : Nat → List Nnf := fun i => (C i).pending
  have hnext : ∀ i, (C i).next = s (i + 1) := by
    intro i; have := (hrun i).2.1; rw [(hC i).2] at this; exact this
  have hlab : ∀ i, (C i).label.eval (w i) = true := by
    intro i; have := (hrun i).2.2; rw [(hC i).2] at this; exact this
  have HV : RunValid w s P L := by
    intro i g hg
    obtain ⟨ch, hch, hv, hn, hp⟩ := succs_sound L (s i) (C i) (w i) (hC i).1 (hlab i) g hg
    exact ⟨ch, hch, hv, fun h hh => hnext i ▸ hn h hh, hp⟩
  have hacc' : ∀ u, u ∈ Nnf.subs ψ → u.isUntil = true → InfinitelyOften (fun i => u ∉ P i) := by
    intro u hu hut n
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((mem_untilsOf ψ u).mpr ⟨hu, hut⟩)
    have hjlt : j < (untilsOf ψ).length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨m, hm, hmark⟩ := hacc j (by simp only [tableauSAut]; omega) n
    refine ⟨m, hm, ?_⟩
    rcases hmark with hmark | hmark
    · rw [(hC m).2] at hmark
      rcases (mem_choiceMarks _ _ _ _).mp hmark with hmark | ⟨_, _, hjl⟩
      · obtain ⟨u', hu', hn⟩ := (mem_marksOf _ _ _).mp hmark
        rw [hj] at hu'; cases hu'; exact hn
      · omega
    · exact absurd hmark List.not_mem_nil
  have hBP : hasSereEv ψ = true → InfinitelyOften (fun i => hasMarked (s i) = false) := by
    intro hb n
    obtain ⟨m, hm, hmark⟩ := hacc (untilsOf ψ).length (by simp [tableauSAut, hb]) n
    refine ⟨m + 1, by omega, ?_⟩
    rcases hmark with hmark | hmark
    · rw [(hC m).2] at hmark
      rcases (mem_choiceMarks _ _ _ _).mp hmark with hmark | ⟨_, hnm, _⟩
      · exact absurd (marksOf_lt _ _ _ hmark) (Nat.lt_irrefl _)
      · rw [← hnext]; exact hnm
    · exact absurd hmark List.not_mem_nil
  have hcov : Cov (s 0) ψ := by
    rw [h0]; exact reduceState_cov [ψ] ψ (List.mem_singleton.mpr rfl)
  obtain ⟨ch, hch, hv⟩ := cov_valid HV hcov
  exact valid_sat HV hL ψ hacc' hBP ψ (Nnf.self_mem_subs ψ) 0 ch hch hv

end Ltl2tgba
