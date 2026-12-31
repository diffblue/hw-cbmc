/-
  The circuits of `Circuit.lean` compute the operators of `BitVec`.

  `Rep env g l b`: the literal `l` of the graph `g` has the value `b` for
  the inputs `env`; `RepV env g x v`: the literals `x` have the bits of `v`.
  `Ok m g Q`: running `m` on `g` gives a well-formed graph in which the
  old literals have their old values, and a result that satisfies `Q`.
-/

import simulation.Circuit

namespace SV.Sim.Rand

/-! ## Well-formed graphs and their extensions -/

structure Aig.WF (g : Aig) : Prop where
  pos  : 0 < g.nodes.size
  hash : ∀ k l, g.hash[k]? = some l → l % 2 = 0 ∧ l / 2 < g.nodes.size ∧ g.gate? (l / 2) = some k

theorem wf_default : ({} : Aig).WF := ⟨by decide, by intro k l h; simp at h⟩

/-- `g'` has the nodes of `g`. -/
structure Aig.Ext (g g' : Aig) : Prop where
  size : g.nodes.size ≤ g'.nodes.size
  same : ∀ i, i < g.nodes.size → g'.nodes[i]! = g.nodes[i]!

theorem Aig.Ext.refl (g : Aig) : g.Ext g := ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem Aig.Ext.trans {g h k : Aig} (a : g.Ext h) (b : h.Ext k) : g.Ext k :=
  ⟨Nat.le_trans a.size b.size,
   fun i hi => (b.same i (Nat.lt_of_lt_of_le hi a.size)).trans (a.same i hi)⟩

theorem gate?_ext {g g' : Aig} (e : g.Ext g') {n : Nat} (hn : n < g.nodes.size) :
    g'.gate? n = g.gate? n := by unfold Aig.gate?; rw [e.same n hn]

theorem val_ext {g g' : Aig} (e : g.Ext g') (env : Nat → Bool) (n : Nat) (hn : n < g.nodes.size) :
    g'.val env n = g.val env n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [val_zero, val_zero]
    · cases h : g.gate? n with
      | some p =>
        obtain ⟨a, b⟩ := p
        have hlt := Aig.gate?_lt h
        rw [val_gate env h, val_gate env ((gate?_ext e hn).trans h)]
        unfold litv
        rw [ih _ hlt.1 (by omega), ih _ hlt.2 (by omega)]
      | none =>
        have h' := (gate?_ext e hn).trans h
        rw [Aig.val, Aig.val, ite_eq_right h0, ite_eq_right h0]
        split
        · rename_i q; rw [h'] at q; cases q
        · split
          · rename_i q; rw [h] at q; cases q
          · rfl

theorem push_ext (g : Aig) (x : Nat × Nat) (h : Std.HashMap (Nat × Nat) Nat) :
    g.Ext { nodes := g.nodes.push x, hash := h } :=
  ⟨by simp, fun i hi => by
    simp only [getElem!_def, Array.getElem?_push]
    rw [ite_eq_right (by omega)]⟩

/-! ## Represented values -/

section
variable {env : Nat → Bool}

def Rep (env : Nat → Bool) (g : Aig) (l : Nat) (b : Bool) : Prop :=
  l / 2 < g.nodes.size ∧ litv (g.val env) l = b

theorem Rep.ext {g g' : Aig} {l : Nat} {b : Bool} (h : Rep env g l b) (e : g.Ext g') :
    Rep env g' l b :=
  ⟨Nat.lt_of_lt_of_le h.1 e.size, by
    have := h.2; unfold litv at *; rw [val_ext e env _ h.1]; exact this⟩

theorem Rep.not {g : Aig} {l : Nat} {b : Bool} (h : Rep env g l b) : Rep env g (lnot l) (!b) :=
  ⟨by rw [lnot_div]; exact h.1, by rw [litv_lnot, h.2]⟩

theorem Rep.congr {g : Aig} {l : Nat} {b c : Bool} (h : Rep env g l b) (e : b = c) : Rep env g l c :=
  e ▸ h

theorem rep_false {g : Aig} (w : g.WF) : Rep env g 0 false :=
  ⟨w.pos, by simp [litv, val_zero]⟩
theorem rep_true {g : Aig} (w : g.WF) : Rep env g 1 true :=
  ⟨w.pos, by simp [litv, val_zero]⟩
theorem rep_ofBool {g : Aig} (w : g.WF) (b : Bool) : Rep env g (ofBool b) b := by
  cases b
  · exact rep_false w
  · exact rep_true w

/-! ## Computations -/

def Ok (m : GM α) (g : Aig) (Q : α → Aig → Prop) : Prop :=
  (m.run g).2.WF ∧ g.Ext (m.run g).2 ∧ Q (m.run g).1 (m.run g).2

theorem Ok.pure {a : α} {g : Aig} {Q : α → Aig → Prop} (w : g.WF) (h : Q a g) :
    Ok (pure a) g Q := ⟨w, .refl g, h⟩

theorem Ok.bind {m : GM α} {f : α → GM β} {g : Aig} {P : α → Aig → Prop} {Q : β → Aig → Prop}
    (h : Ok m g P) (k : ∀ a g', g'.WF → g.Ext g' → P a g' → Ok (f a) g' Q) : Ok (m >>= f) g Q := by
  obtain ⟨w, e, p⟩ := h
  obtain ⟨w', e', q⟩ := k _ _ w e p
  exact ⟨w', e.trans e', q⟩

theorem Ok.mono {m : GM α} {g : Aig} {P Q : α → Aig → Prop} (h : Ok m g P)
    (k : ∀ a g', g'.WF → g.Ext g' → P a g' → Q a g') : Ok m g Q :=
  ⟨h.1, h.2.1, k _ _ h.1 h.2.1 h.2.2⟩

/-- An invariant `I i a g` of a loop. -/
theorem Ok.loop {n : Nat} {a : α} {f : Nat → α → GM α} {g : Aig} {I : Nat → α → Aig → Prop}
    (w : g.WF) (h0 : I 0 a g)
    (step : ∀ i a g', i < n → g'.WF → g.Ext g' → I i a g' → Ok (f i a) g' (I (i + 1))) :
    Ok (loop n a f) g (I n) := by
  suffices ∀ k i a g', i + k = n → g'.WF → g.Ext g' → I i a g' → Ok (loop.go f k i a) g' (I n) from
    this n 0 a g (by omega) w (.refl g) h0
  intro k
  induction k with
  | zero => intro i a g' hi w' _ h; have : i = n := by omega
            subst this; exact Ok.pure w' h
  | succ k ih =>
    intro i a g' hi w' e h
    unfold loop.go
    exact Ok.bind (step i a g' (by omega) w' e h) fun a' g'' w'' e'' h' =>
      ih (i + 1) a' g'' (by omega) w'' (e.trans e'') h'

/-! ## Gates -/

theorem input_ok {g : Aig} (w : g.WF) :
    Ok input g fun l g' => l = 2 * g.nodes.size ∧ Rep env g' l (env g.nodes.size) := by
  have e := push_ext g (0, 0) g.hash
  have hg : ({ g with nodes := g.nodes.push (0, 0) } : Aig).gate? g.nodes.size = none := by
    simp [Aig.gate?]
  refine ⟨⟨by simp [input, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure], ?_⟩, e, rfl, ?_, ?_⟩
  · intro k l h
    obtain ⟨a, b, c⟩ := w.hash k l h
    exact ⟨a, Nat.lt_of_lt_of_le b e.size, (gate?_ext e b).trans c⟩
  · show 2 * g.nodes.size / 2 < (g.nodes.push (0, 0)).size
    simp
  · show litv (Aig.val { g with nodes := g.nodes.push (0, 0) } env) (2 * g.nodes.size) = _
    have h1 : 2 * g.nodes.size / 2 = g.nodes.size := by omega
    have h2 : 2 * g.nodes.size % 2 = 0 := by omega
    have := w.pos
    unfold litv
    rw [h1, h2, Aig.val, ite_eq_right (by omega)]
    split
    · rename_i q; rw [hg] at q; cases q
    · simp

theorem mkAnd_ok {g : Aig} (w : g.WF) {a b : Nat} {p q : Bool} (ha : Rep env g a p) (hb : Rep env g b q) :
    Ok (mkAnd a b) g fun l g' => Rep env g' l (p && q) := by
  -- the operands in ascending order
  suffices H : ∀ a b p q, a ≤ b → Rep env g a p → Rep env g b q →
      Ok (do
        if a == 0 || a == lnot b then return 0
        if a == 1 || a == b then return b
        match (← get).hash.get? (a, b) with
        | some l => return l
        | none => modifyGet fun g =>
          let l := 2 * g.nodes.size
          (l, { nodes := g.nodes.push (a, b), hash := g.hash.insert (a, b) l }) : GM Nat) g
        fun l g' => Rep env g' l (p && q) by
    unfold mkAnd
    by_cases h : a ≤ b
    · simp only [ite_eq_left h]; exact H a b p q h ha hb
    · simp only [ite_eq_right h]
      exact (H b a q p (by omega) hb ha).mono fun _ _ _ _ r => r.congr (Bool.and_comm _ _)
  intro a b p q hab ha hb
  by_cases h0 : a = 0
  · subst h0
    have : p = false := by have := ha.2; simpa [litv, val_zero] using this.symm
    subst this
    exact Ok.pure w (by simpa using rep_false w)
  by_cases h1 : a = lnot b
  · have : p = !q := by rw [← ha.2, h1, litv_lnot, hb.2]
    subst this
    rw [ite_eq_left (by simp [h1])]
    exact Ok.pure w ((rep_false w).congr (by cases q <;> rfl))
  rw [ite_eq_right (by simp [h0, h1])]
  by_cases h2 : a = 1
  · have : p = true := by have := ha.2; rw [h2] at this; simpa [litv, val_zero] using this.symm
    subst this
    rw [ite_eq_left (by simp [h2])]
    exact Ok.pure w (by simpa using hb)
  by_cases h3 : a = b
  · have : p = q := by rw [← ha.2, h3, hb.2]
    subst this
    rw [ite_eq_left (by simp [h3])]
    exact Ok.pure w (hb.congr (by simp))
  rw [ite_eq_right (by simp [h2, h3])]
  cases hh : g.hash[(a, b)]? with
  | some l =>
    obtain ⟨e0, lt, hg⟩ := w.hash _ _ hh
    have : Rep env g l (p && q) := ⟨lt, by
      unfold litv; rw [val_gate env hg, ha.2, hb.2, e0]; simp⟩
    have run : (do
        match (← get).hash.get? (a, b) with
        | some l => return l
        | none => modifyGet fun g =>
          let l := 2 * g.nodes.size
          (l, { nodes := g.nodes.push (a, b), hash := g.hash.insert (a, b) l }) : GM Nat).run g = (l, g) := by
      simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hh]
    unfold Ok; rw [run]
    exact ⟨w, .refl g, this⟩
  | none =>
    let g' : Aig := { nodes := g.nodes.push (a, b), hash := g.hash.insert (a, b) (2 * g.nodes.size) }
    have run : (do
        match (← get).hash.get? (a, b) with
        | some l => return l
        | none => modifyGet fun g =>
          let l := 2 * g.nodes.size
          (l, { nodes := g.nodes.push (a, b), hash := g.hash.insert (a, b) l }) : GM Nat).run g
        = (2 * g.nodes.size, g') := by
      simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, hh,
        modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, g']
    have e : g.Ext g' := push_ext g _ _
    have hw := w.pos
    have hg : g'.gate? g.nodes.size = some (a, b) := by
      have ha1 := ha.1
      have hb1 := hb.1
      simp only [Aig.gate?, g', getElem!_def, Array.getElem?_push_size]
      have : g.nodes ≠ #[] := by intro e; simp [e] at hw
      rw [ite_eq_left]
      simp [ha1, hb1, h0, this]
    have h1 : 2 * g.nodes.size / 2 = g.nodes.size := by omega
    have h2 : 2 * g.nodes.size % 2 = 0 := by omega
    have hs : g'.nodes.size = g.nodes.size + 1 := by simp [g']
    unfold Ok; rw [run]
    refine ⟨⟨by show 0 < g'.nodes.size; omega, ?_⟩, e, by show 2 * g.nodes.size / 2 < g'.nodes.size; omega, ?_⟩
    · intro k l h
      simp only [g', Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i hk
        have hk : (a, b) = k := by simpa using hk
        cases h; subst hk
        exact ⟨h2, by show _ < g'.nodes.size; omega, by rw [h1]; exact hg⟩
      · obtain ⟨x, y, z⟩ := w.hash k l h
        exact ⟨x, Nat.lt_of_lt_of_le y e.size, (gate?_ext e y).trans z⟩
    · show litv (g'.val env) (2 * g.nodes.size) = _
      have := (ha.ext e).2
      have := (hb.ext e).2
      unfold litv
      rw [h1, h2, val_gate env hg]
      simp [*]

theorem mkOr_ok {g : Aig} (w : g.WF) {a b : Nat} {p q : Bool} (ha : Rep env g a p) (hb : Rep env g b q) :
    Ok (mkOr a b) g fun l g' => Rep env g' l (p || q) :=
  Ok.bind (mkAnd_ok w ha.not hb.not) fun _ _ w _ h => Ok.pure w (h.not.congr (by simp))

theorem mkImp_ok {g : Aig} (w : g.WF) {a b : Nat} {p q : Bool} (ha : Rep env g a p) (hb : Rep env g b q) :
    Ok (mkImp a b) g fun l g' => Rep env g' l (!p || q) := mkOr_ok w ha.not hb

theorem const_le {g : Aig} {a : Nat} {p : Bool} (h : Rep env g a p) (h1 : a ≤ 1) : p = (a == 1) := by
  have := h.2
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl <;> simp_all [litv, val_zero]

theorem mkXor_ok {g : Aig} (w : g.WF) {a b : Nat} {p q : Bool} (ha : Rep env g a p) (hb : Rep env g b q) :
    Ok (mkXor a b) g fun l g' => Rep env g' l (p ^^ q) := by
  unfold mkXor
  by_cases h : a ≤ 1
  · have hp := const_le ha h
    rw [ite_eq_left h]
    apply Ok.pure w
    split <;> rename_i h1
    · exact hb.not.congr (by simp [hp, h1])
    · exact hb.congr (by simp [hp, h1])
  rw [ite_eq_right h]
  by_cases h : b ≤ 1
  · have hq := const_le hb h
    simp only [ite_eq_left h]
    apply Ok.pure w
    split <;> rename_i h1
    · exact ha.not.congr (by simp [hq, h1])
    · exact ha.congr (by simp [hq, h1])
  simp only [ite_eq_right h]
  exact Ok.bind (mkAnd_ok w ha hb.not) fun x g1 w1 e1 hx =>
    Ok.bind (mkAnd_ok w1 (ha.ext e1).not (hb.ext e1)) fun y g2 w2 e2 hy =>
      (mkOr_ok w2 (hx.ext e2) hy).mono fun _ _ _ _ r => r.congr (by cases p <;> cases q <;> rfl)

theorem mkIte_ok {g : Aig} (w : g.WF) {c a b : Nat} {r p q : Bool} (hc : Rep env g c r)
    (ha : Rep env g a p) (hb : Rep env g b q) :
    Ok (mkIte c a b) g fun l g' => Rep env g' l (if r then p else q) := by
  unfold mkIte
  by_cases h : a = b
  · subst h
    have : p = q := by rw [← ha.2, hb.2]
    subst this
    rw [ite_eq_left (by simp)]
    exact Ok.pure w (ha.congr (by simp))
  rw [ite_eq_right (by simpa using h)]
  exact Ok.bind (mkAnd_ok w hc ha) fun x g1 w1 e1 hx =>
    Ok.bind (mkAnd_ok w1 (hc.ext e1).not (hb.ext e1)) fun y g2 w2 e2 hy =>
      (mkOr_ok w2 (hx.ext e2) hy).mono fun _ _ _ _ s => s.congr (by cases r <;> cases p <;> cases q <;> rfl)

/-! ## Vectors -/

theorem get_def (x : Bits) (i : Nat) : x[i]! = x[i]?.getD 0 := by
  rw [getElem!_def]; cases x[i]? <;> rfl

def RepV (env : Nat → Bool) (g : Aig) (x : Bits) (v : BitVec w) : Prop :=
  x.size = w ∧ ∀ i, i < w → Rep env g x[i]! (v.getLsbD i)

theorem RepV.ext {g g' : Aig} {x : Bits} {v : BitVec w} (h : RepV env g x v) (e : g.Ext g') :
    RepV env g' x v := ⟨h.1, fun i hi => (h.2 i hi).ext e⟩

/-- `x` has the bits `f 0`, ..., `f (n - 1)`. -/
def RepF (env : Nat → Bool) (g : Aig) (x : Bits) (n : Nat) (f : Nat → Bool) : Prop :=
  x.size = n ∧ ∀ i, i < n → Rep env g x[i]! (f i)

theorem RepF.push {g : Aig} {x : Bits} {n : Nat} {f : Nat → Bool} {l : Nat}
    (h : RepF env g x n f) (hl : Rep env g l (f n)) : RepF env g (x.push l) (n + 1) f := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  by_cases e : i = n
  · subst e; have := h.1; subst this
    simpa [getElem!_def] using hl
  · have := h.2 i (by omega)
    have hs := h.1
    simp only [getElem!_def, Array.getElem?_push] at this ⊢
    rw [ite_eq_right (by omega)]; exact this

theorem RepF.ext {g g' : Aig} {x : Bits} {n : Nat} {f : Nat → Bool} (h : RepF env g x n f)
    (e : g.Ext g') : RepF env g' x n f := ⟨h.1, fun i hi => (h.2 i hi).ext e⟩

theorem RepF.nil {g : Aig} {f : Nat → Bool} : RepF env g #[] 0 f := ⟨rfl, by intro i h; omega⟩

theorem build_ok {g : Aig} (w : g.WF) {n : Nat} {f : Nat → GM Lit} {v : Nat → Bool}
    (h : ∀ i g', i < n → g'.WF → g.Ext g' → Ok (f i) g' fun l g'' => Rep env g'' l (v i)) :
    Ok (Bits.build n f) g fun x g' => RepF env g' x n v :=
  Ok.loop (I := fun i x g' => RepF env g' x i v) w .nil fun i _ g' hi w' e hx =>
    Ok.bind (h i g' hi w' e) fun _ _ w'' e' hl => Ok.pure w'' ((hx.ext e').push hl)

theorem RepF.toV {g : Aig} {x : Bits} {w : Nat} {f : Nat → Bool} {v : BitVec w}
    (h : RepF env g x w f) (e : ∀ i, i < w → f i = v.getLsbD i) : RepV env g x v :=
  ⟨h.1, fun i hi => (h.2 i hi).congr (e i hi)⟩

theorem RepV.cast {g : Aig} {x : Bits} {v u : BitVec w} (h : RepV env g x v) (e : v = u) :
    RepV env g x u := e ▸ h

theorem ofNat_rep {g : Aig} (wf : g.WF) (w n : Nat) : RepV env g (Bits.ofNat w n) (BitVec.ofNat w n) := by
  refine ⟨by simp [Bits.ofNat], fun i hi => ?_⟩
  have : (Bits.ofNat w n)[i]! = ofBool (n.testBit i) := by
    simp [Bits.ofNat, hi]
  rw [this]
  exact (rep_ofBool wf _).congr (by rw [BitVec.getLsbD_ofNat]; simp [hi])

theorem not_rep {g : Aig} {x : Bits} {v : BitVec w} (h : RepV env g x v) :
    RepV env g (Bits.not x) (~~~v) := by
  refine ⟨by simp [Bits.not, h.1], fun i hi => ?_⟩
  have hs := h.1
  have : (Bits.not x)[i]! = lnot x[i]! := by simp [Bits.not, hs, hi]
  rw [this]
  exact (h.2 i hi).not.congr (by simp [hi])

/-- Reading beyond the end gives the literal false. -/
theorem RepV.get {g : Aig} (wf : g.WF) {x : Bits} {v : BitVec w} (h : RepV env g x v) (i : Nat) :
    Rep env g x[i]! (v.getLsbD i) := by
  by_cases hi : i < w
  · exact h.2 i hi
  · have hs := h.1
    have : x[i]! = 0 := by simp [hs, Nat.not_lt.1 hi]
    rw [this]
    exact (rep_false wf).congr (by simp [Nat.not_lt.1 hi])

theorem addc_ok {g : Aig} (wf : g.WF) {x y : Bits} {c : Nat} {v u : BitVec w} {b : Bool}
    (hx : RepV env g x v) (hy : RepV env g y u) (hc : Rep env g c b) :
    Ok (Bits.addc x y c) g fun z g' => RepV env g' z (v + u + BitVec.setWidth w (BitVec.ofBool b)) := by
  have hs := hx.1
  unfold Bits.addc
  refine Ok.bind (Ok.loop (I := fun i s g' =>
    RepF env g' s.1 i (fun i => (v + u + BitVec.setWidth w (BitVec.ofBool b)).getLsbD i) ∧
    Rep env g' s.2 (BitVec.carry i v u b)) wf ⟨.nil, hc.congr (by simp)⟩ ?_)
    fun s g' w' _ h => Ok.pure w' ((hs ▸ h.1).toV fun _ _ => rfl)
  rintro i ⟨out, c⟩ g' hi w' e ⟨ho, hc⟩
  have hi : i < w := by omega
  have ha := (hx.2 i hi).ext e
  have hb := (hy.2 i hi).ext e
  refine Ok.bind (mkXor_ok w' ha hb) fun p g1 w1 e1 hp => ?_
  refine Ok.bind (mkXor_ok w1 hp (hc.ext e1)) fun o g2 w2 e2 h2 => ?_
  refine Ok.bind (mkAnd_ok w2 ((ha.ext e1).ext e2) ((hb.ext e1).ext e2)) fun r g3 w3 e3 h3 => ?_
  refine Ok.bind (mkAnd_ok w3 ((hp.ext e2).ext e3) (((hc.ext e1).ext e2).ext e3)) fun s g4 w4 e4 h4 => ?_
  refine Ok.bind (mkOr_ok w4 (h3.ext e4) h4) fun t g5 w5 e5 h5 => ?_
  refine Ok.pure w5 ⟨((((((ho.ext e1).ext e2).ext e3).ext e4).ext e5)).push
    ((((h2.ext e3).ext e4).ext e5).congr ?_), h5.congr ?_⟩
  · rw [BitVec.getLsbD_add_add_bool hi]
    cases v.getLsbD i <;> cases u.getLsbD i <;> cases BitVec.carry i v u b <;> rfl
  · rw [BitVec.carry_succ]
    cases v.getLsbD i <;> cases u.getLsbD i <;> cases BitVec.carry i v u b <;> rfl

theorem add_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w}
    (hx : RepV env g x v) (hy : RepV env g y u) :
    Ok (Bits.add x y) g fun z g' => RepV env g' z (v + u) :=
  (addc_ok wf hx hy (rep_false wf)).mono fun _ _ _ _ h => h.cast (by simp)

theorem one_eq : BitVec.setWidth w (BitVec.ofBool true) = 1#w := by
  apply BitVec.eq_of_toNat_eq; simp

theorem sub_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w}
    (hx : RepV env g x v) (hy : RepV env g y u) :
    Ok (Bits.sub x y) g fun z g' => RepV env g' z (v - u) :=
  (addc_ok wf hx (not_rep hy) (rep_true wf)).mono fun _ _ _ _ h => h.cast (by
    rw [one_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc])

theorem neg_ok {g : Aig} (wf : g.WF) {x : Bits} {v : BitVec w} (hx : RepV env g x v) :
    Ok (Bits.neg x) g fun z g' => RepV env g' z (-v) := by
  have hz : RepV env g (x.map fun _ => 0) (0#w) := by
    refine ⟨by simp [hx.1], fun i hi => ?_⟩
    have hs := hx.1
    have : (x.map fun _ => 0)[i]! = 0 := by simp [hs, hi]
    rw [this]; exact (rep_false wf).congr (by simp)
  exact (addc_ok wf hz (not_rep hx) (rep_true wf)).mono fun _ _ _ _ h => h.cast (by
    rw [one_eq, BitVec.neg_eq_not_add, BitVec.zero_add])

theorem zipM_ok {g : Aig} (wf : g.WF) {f : Lit → Lit → GM Lit} {k : Bool → Bool → Bool} {x y : Bits}
    {v u z : BitVec w} (hx : RepV env g x v) (hy : RepV env g y u)
    (hf : ∀ {g' a b p q}, g'.WF → g.Ext g' → Rep env g' a p → Rep env g' b q →
      Ok (f a b) g' fun l g'' => Rep env g'' l (k p q))
    (hz : ∀ i, i < w → z.getLsbD i = k (v.getLsbD i) (u.getLsbD i)) :
    Ok (Bits.zipM f x y) g fun r g' => RepV env g' r z :=
  (build_ok wf (v := fun i => k (v.getLsbD i) (u.getLsbD i)) fun i _ hi w' e =>
    hf w' e ((hx.2 i (hx.1 ▸ hi)).ext e) ((hy.2 i (hx.1 ▸ hi)).ext e)).mono
    fun _ _ _ _ h => (hx.1 ▸ h).toV fun i hi => (hz i hi).symm

theorem and_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w} (hx : RepV env g x v)
    (hy : RepV env g y u) : Ok (Bits.zipM mkAnd x y) g fun r g' => RepV env g' r (v &&& u) :=
  zipM_ok (k := (· && ·)) wf hx hy (fun w _ a b => mkAnd_ok w a b) (by simp)
theorem or_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w} (hx : RepV env g x v)
    (hy : RepV env g y u) : Ok (Bits.zipM mkOr x y) g fun r g' => RepV env g' r (v ||| u) :=
  zipM_ok (k := (· || ·)) wf hx hy (fun w _ a b => mkOr_ok w a b) (by simp)
theorem xor_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w} (hx : RepV env g x v)
    (hy : RepV env g y u) : Ok (Bits.zipM mkXor x y) g fun r g' => RepV env g' r (v ^^^ u) :=
  zipM_ok (k := (· ^^ ·)) wf hx hy (fun w _ a b => mkXor_ok w a b) (by simp)

theorem ite_ok {g : Aig} (wf : g.WF) {c : Nat} {r : Bool} {x y : Bits} {v u : BitVec w}
    (hc : Rep env g c r) (hx : RepV env g x v) (hy : RepV env g y u) :
    Ok (Bits.ite c x y) g fun z g' => RepV env g' z (if r then v else u) :=
  zipM_ok (k := fun p q => if r then p else q) wf hx hy
    (fun w e a b => mkIte_ok w (hc.ext e) a b) (by cases r <;> simp)

/-! ### Multiplication -/

theorem mod_succ (v : BitVec w) (i : Nat) :
    v.toNat % 2 ^ (i + 1) = v.toNat % 2 ^ i + 2 ^ i * (v.getLsbD i).toNat := by
  rw [Nat.pow_succ, Nat.mod_mul, BitVec.getLsbD, Nat.toNat_testBit]


theorem mul_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w}
    (hx : RepV env g x v) (hy : RepV env g y u) :
    Ok (Bits.mul x y) g fun z g' => RepV env g' z (v * u) := by
  have hs := hx.1
  subst hs
  unfold Bits.mul
  refine (Ok.loop (I := fun i acc g' =>
    RepV env g' acc (BitVec.ofNat x.size (v.toNat * (u.toNat % 2 ^ i)))) wf ?_ ?_).mono ?_
  · exact (ofNat_rep wf _ _).cast (by simp [Nat.mod_one])
  · intro i acc g' hi w' e ha
    have hb := (hy.2 i hi).ext e
    have bit : u.toNat % 2 ^ (i + 1) = u.toNat % 2 ^ i + 2 ^ i * (u.getLsbD i).toNat := by
      exact mod_succ _ _
    by_cases h0 : y[i]! = 0
    · have : u.getLsbD i = false := by
        rw [h0] at hb; simpa [litv, val_zero] using hb.2.symm
      simp only [h0, beq_self_eq_true, ite_true]
      exact Ok.pure w' (ha.cast (by rw [bit, this]; simp))
    · simp only [beq_iff_eq, h0, ite_false]
      refine Ok.bind (build_ok (env := env) w' (v := fun j => if j < i then false else u.getLsbD i && v.getLsbD (j - i))
        fun j g1 hj w1 e1 => ?_) fun row g1 w1 e1 hr => ?_
      · split
        · exact Ok.pure w1 (rep_false w1)
        · exact mkAnd_ok w1 (hb.ext e1) (((hx.2 (j - i) (by omega)).ext e).ext e1)
      · have hr : RepV env g1 row (if u.getLsbD i then v <<< i else 0#x.size) := hr.toV fun j hj => by
          cases u.getLsbD i
          · simp
          · simp only [ite_true, BitVec.getLsbD_shiftLeft]
            by_cases h : j < i <;> simp [h, hj]
        refine (add_ok w1 (ha.ext e1) hr).mono fun _ _ _ _ h => h.cast ?_
        apply BitVec.eq_of_toNat_eq
        rw [bit]
        cases u.getLsbD i
        · simp
        · simp only [ite_true, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
            Bool.toNat_true, Nat.mul_one, Nat.mul_add, Nat.shiftLeft_eq, Nat.add_mod_mod, Nat.mod_add_mod]
  · intro z g' _ _ h
    exact h.cast (by rw [Nat.mod_eq_of_lt u.isLt]; apply BitVec.eq_of_toNat_eq; simp)

/-! ### Comparison -/

theorem eq_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w}
    (hx : RepV env g x v) (hy : RepV env g y u) :
    Ok (Bits.eq x y) g fun l g' => Rep env g' l (v == u) := by
  have hs := hx.1
  subst hs
  unfold Bits.eq
  refine (Ok.loop (I := fun i r g' => Rep env g' r (decide (v.toNat % 2 ^ i = u.toNat % 2 ^ i)))
    wf ((rep_true wf).congr (by simp [Nat.mod_one])) ?_).mono ?_
  · intro i r g' hi w' e hr
    refine Ok.bind (mkXor_ok w' ((hx.2 i hi).ext e) ((hy.2 i hi).ext e)) fun p g1 w1 e1 hp => ?_
    refine (mkAnd_ok w1 (hr.ext e1) hp.not).mono fun _ _ _ _ h => h.congr ?_
    have h1 : v.toNat % 2 ^ (i + 1) = v.toNat % 2 ^ i + 2 ^ i * (v.getLsbD i).toNat := by
      exact mod_succ _ _
    have h2 : u.toNat % 2 ^ (i + 1) = u.toNat % 2 ^ i + 2 ^ i * (u.getLsbD i).toNat := by
      exact mod_succ _ _
    have b1 : v.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have b2 : u.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    rw [h1, h2, Bool.eq_iff_iff]
    cases v.getLsbD i <;> cases u.getLsbD i <;> simp <;> omega
  · intro l g' _ _ h
    refine h.congr ?_
    rw [Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt u.isLt, Bool.eq_iff_iff]
    simp [BitVec.toNat_inj]

theorem lt_step (v u : BitVec w) (i : Nat) :
    (if (v.getLsbD i ^^ u.getLsbD i) then u.getLsbD i else decide (v.toNat % 2 ^ i < u.toNat % 2 ^ i))
      = decide (v.toNat % 2 ^ (i + 1) < u.toNat % 2 ^ (i + 1)) := by
  have h1 : v.toNat % 2 ^ (i + 1) = v.toNat % 2 ^ i + 2 ^ i * (v.getLsbD i).toNat := by
    exact mod_succ _ _
  have h2 : u.toNat % 2 ^ (i + 1) = u.toNat % 2 ^ i + 2 ^ i * (u.getLsbD i).toNat := by
    exact mod_succ _ _
  have b1 : v.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have b2 : u.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  rw [h1, h2, Bool.eq_iff_iff]
  cases v.getLsbD i <;> cases u.getLsbD i <;> simp <;> omega

theorem lt_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w} (signed : Bool)
    (hx : RepV env g x v) (hy : RepV env g y u) :
    Ok (Bits.lt x y signed) g fun l g' => Rep env g' l (if signed then v.slt u else v.ult u) := by
  have hs := hx.1
  subst hs
  unfold Bits.lt
  refine (Ok.loop (I := fun i r g' => Rep env g' r (if signed && i == x.size then v.slt u
    else decide (v.toNat % 2 ^ i < u.toNat % 2 ^ i))) wf ((rep_false wf).congr ?_) ?_).mono ?_
  · split
    · rename_i h
      have h0 : x.size = 0 := by simp at h; omega
      have : v = u := by apply BitVec.eq_of_getLsbD_eq; intro i hi; omega
      subst this; simp [BitVec.slt_eq_decide]
    · simp [Nat.mod_one]
  · intro i r g' hi w' e hr
    have ha := (hx.2 i hi).ext e
    have hb := (hy.2 i hi).ext e
    have hn : (signed && i == x.size) = false := by
      have : (i == x.size) = false := by simp; omega
      simp [this]
    rw [hn] at hr
    simp only [Bool.false_eq_true, ite_false] at hr
    by_cases h : (signed && i + 1 == x.size) = true
    · have h' := h
      simp only [h, ite_true]
      refine Ok.bind (mkXor_ok w' hb ha) fun p g1 w1 e1 hp => ?_
      refine (mkIte_ok w1 hp (ha.ext e1) (hr.ext e1)).mono fun _ _ _ _ h => h.congr ?_
      have hw : i + 1 = x.size := by simpa using (Bool.and_eq_true_iff.1 h').2
      have m1 : v.msb = v.getLsbD i := by rw [BitVec.msb_eq_getLsbD_last]; congr 1; omega
      have m2 : u.msb = u.getLsbD i := by rw [BitVec.msb_eq_getLsbD_last]; congr 1; omega
      have l := lt_step v u i
      rw [hw, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt u.isLt, ← BitVec.ult_eq_decide] at l
      rw [BitVec.slt_eq_ult, m1, m2, ← l]
      cases v.getLsbD i <;> cases u.getLsbD i <;> simp
    · simp only [h]
      refine Ok.bind (mkXor_ok w' ha hb) fun p g1 w1 e1 hp => ?_
      exact (mkIte_ok w1 hp (hb.ext e1) (hr.ext e1)).mono fun _ _ _ _ h => h.congr (lt_step v u i)
  · intro l g' _ _ h
    refine h.congr ?_
    rw [Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt u.isLt]
    simp [BitVec.ult_eq_decide]

/-! ### Division -/

theorem size_append1 (a : Nat) (r : Bits) (w : Nat) (h : r.size = w + 1) :
    (#[a] ++ r.extract 0 w).size = w + 1 := by simp [h]; omega

theorem get_append1 (a : Nat) (r : Bits) (w i : Nat) (h : r.size = w + 1) (hi : i < w + 1) :
    (#[a] ++ r.extract 0 w)[i]! = if i = 0 then a else r[i - 1]! := by
  rw [get_def, get_def, Array.getElem?_append]
  cases i with
  | zero => simp
  | succ i =>
    have h1 : i < min w r.size := by omega
    have h2 : i < r.size := by omega
    simp [h1, h2]

/-- Bit `i` of `2 * r + b`. -/
theorem testBit_shift1 (r : Nat) (b : Bool) (i : Nat) :
    (2 * r + b.toNat).testBit i = if i = 0 then b else r.testBit (i - 1) := by
  cases i with
  | zero => cases b <;> simp [Nat.testBit_zero] <;> omega
  | succ i =>
    rw [Nat.testBit_succ]
    have : (2 * r + b.toNat) / 2 = r := by cases b <;> simp <;> omega
    simp [this]

theorem div_step (r q u b : Nat) (hr : r < u) (hb : b < 2) :
    (2 * (u * q + r) + b) / u = 2 * q + (if u ≤ 2 * r + b then 1 else 0) ∧
    (2 * (u * q + r) + b) % u = (if u ≤ 2 * r + b then 2 * r + b - u else 2 * r + b) := by
  have hu : 0 < u := by omega
  have e : 2 * (u * q + r) + b = (2 * r + b) + u * (2 * q) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 u, Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_div_left _ _ hu, Nat.add_mul_mod_self_left]
  split
  · rename_i h
    have d : (2 * r + b) / u = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    exact ⟨by omega, by rw [Nat.mod_eq_sub_mod h]; exact Nat.mod_eq_of_lt (by omega)⟩
  · rename_i h
    exact ⟨by rw [Nat.div_eq_of_lt (by omega)]; omega, Nat.mod_eq_of_lt (by omega)⟩

theorem udivmod_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w} (h0 : u ≠ 0#w)
    (hx : RepV env g x v) (hy : RepV env g y u) :
    Ok (Bits.udivmod x y) g fun z g' => RepV env g' z.1 (v / u) ∧ RepV env g' z.2 (v % u) := by
  have hs := hx.1
  subst hs
  have hu : 0 < u.toNat := by
    apply Nat.pos_of_ne_zero; intro h; exact h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hy' : RepV env g (y.push 0) (u.setWidth (x.size + 1)) := by
    have := RepF.push (f := fun i => u.getLsbD i) (l := 0) ⟨hy.1, hy.2⟩ ((rep_false wf).congr (by simp))
    exact this.toV fun i hi => by simp [hi]
  unfold Bits.udivmod
  refine Ok.bind (Ok.loop (I := fun i s g' =>
    RepF env g' s.1 i (fun k => (v.toNat / u.toNat).testBit (x.size - 1 - k)) ∧
    RepV env g' s.2 (BitVec.ofNat (x.size + 1) (v.toNat / 2 ^ (x.size - i) % u.toNat))) wf ?_ ?_) ?_
  · refine ⟨.nil, (ofNat_rep wf _ _).cast ?_⟩
    rw [Nat.sub_zero, Nat.div_eq_of_lt v.isLt, Nat.zero_mod]
  · rintro i ⟨q, r⟩ g' hi w' e ⟨hq, hr⟩
    -- the numbers
    generalize hX : v.toNat / 2 ^ (x.size - i) = X at hr
    generalize hb : v.getLsbD (x.size - 1 - i) = b
    have hX' : v.toNat / 2 ^ (x.size - (i + 1)) = 2 * X + b.toNat := by
      have h1 : x.size - i = (x.size - (i + 1)) + 1 := by omega
      have h2 : x.size - 1 - i = x.size - (i + 1) := by omega
      rw [← hX, ← hb, h1, h2, Nat.pow_succ, ← Nat.div_div_eq_div_mul, BitVec.getLsbD, Nat.toNat_testBit]
      omega
    have hR : X % u.toNat < u.toNat := Nat.mod_lt _ hu
    have hul := u.isLt
    have hbl : b.toNat < 2 := by cases b <;> decide
    have step := div_step (X % u.toNat) (X / u.toNat) u.toNat b.toNat hR hbl
    rw [Nat.div_add_mod] at step
    have hp : 2 ^ (x.size + 1) = 2 * 2 ^ x.size := by rw [Nat.pow_succ]; omega
    -- the shifted remainder
    have hr1 : RepV env g' (#[x[x.size - 1 - i]!] ++ r.extract 0 x.size)
        (BitVec.ofNat (x.size + 1) (2 * (X % u.toNat) + b.toNat)) := by
      refine ⟨size_append1 _ _ _ hr.1, fun k hk => ?_⟩
      rw [get_append1 _ _ _ _ hr.1 hk, BitVec.getLsbD_ofNat, testBit_shift1]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [ite_true]
        exact ((hx.2 _ (by omega)).ext e).congr (by simp [hb])
      · simp only [hk0, ite_false]
        exact (hr.2 (k - 1) (by omega)).congr (by
          rw [BitVec.getLsbD_ofNat]; simp [hk, show k - 1 < x.size + 1 by omega])
    refine Ok.bind (lt_ok w' false hr1 (hy'.ext e)) fun l g1 w1 e1 hl => ?_
    have hge : Rep env g1 (lnot l) (decide (u.toNat ≤ 2 * (X % u.toNat) + b.toNat)) := hl.not.congr (by
      simp only [Bool.false_eq_true, ite_false, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
        BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (a := 2 * _ + _) (by omega), Nat.mod_eq_of_lt (a := u.toNat) (by omega),
        Bool.eq_iff_iff]
      simp)
    refine Ok.bind (sub_ok w1 (hr1.ext e1) ((hy'.ext e).ext e1)) fun d g2 w2 e2 hd => ?_
    refine Ok.bind (ite_ok w2 (hge.ext e2) hd ((hr1.ext e1).ext e2)) fun r' g3 w3 e3 hr' => ?_
    refine Ok.pure w3 ⟨(((hq.ext e1).ext e2).ext e3).push (((hge.ext e2).ext e3).congr ?_), hr'.cast ?_⟩
    · have hd : v.toNat / u.toNat / 2 ^ (x.size - 1 - i) = (2 * X + b.toNat) / u.toNat := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul,
          show x.size - 1 - i = x.size - (i + 1) by omega, hX']
      rw [Nat.testBit_eq_decide_div_mod_eq, hd, step.1, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      split <;> omega
    · rw [hX', step.2]
      by_cases h : u.toNat ≤ 2 * (X % u.toNat) + b.toNat
      · simp only [h, decide_true, ite_true]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (a := u.toNat) (by omega), Nat.mod_eq_of_lt (a := 2 * _ + _) (by omega),
          Nat.mod_eq_of_lt (a := _ - u.toNat) (by omega)]
        rw [show 2 ^ (x.size + 1) - u.toNat + (2 * (X % u.toNat) + b.toNat)
          = (2 * (X % u.toNat) + b.toNat - u.toNat) + 2 ^ (x.size + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
  · rintro ⟨q, r⟩ g' w' _ ⟨hq, hr⟩
    refine Ok.pure w' ⟨⟨by simp [hq.1], fun i hi => ?_⟩, ⟨by simp [hr.1], fun i hi => ?_⟩⟩
    · have hqs : q.size = x.size := hq.1
      have : q.reverse[i]! = q[x.size - 1 - i]! := by
        rw [get_def, get_def, Array.getElem?_reverse (by omega), hqs]
      show Rep env g' q.reverse[i]! _
      rw [this]
      exact (hq.2 (x.size - 1 - i) (by omega)).congr (by
        show (v.toNat / u.toNat).testBit (x.size - 1 - (x.size - 1 - i)) = _
        rw [show x.size - 1 - (x.size - 1 - i) = i by omega, BitVec.getLsbD, BitVec.toNat_udiv])
    · have hrs : r.size = x.size + 1 := hr.1
      have : (r.extract 0 x.size)[i]! = r[i]! := by
        rw [get_def, get_def, Array.getElem?_extract, ite_eq_left (by omega), Nat.zero_add]
      show Rep env g' (r.extract 0 x.size)[i]! _
      rw [this]
      exact (hr.2 i (by omega)).congr (by
        rw [Nat.sub_self, Nat.pow_zero, Nat.div_one, BitVec.getLsbD_ofNat, BitVec.getLsbD, BitVec.toNat_umod]
        simp [show i < x.size + 1 by omega])

theorem msb_rep {g : Aig} (wf : g.WF) {x : Bits} {v : BitVec w} (h : RepV env g x v) :
    Rep env g (x.back?.getD 0) v.msb := by
  have hs := h.1
  subst hs
  by_cases h0 : x.size = 0
  · have : x = #[] := Array.eq_empty_of_size_eq_zero h0
    have hv : v.msb = false := by rw [BitVec.msb_eq_getLsbD_last]; simp [h0]
    rw [hv, this]; exact rep_false wf
  · have := h.2 (x.size - 1) (by omega)
    rw [BitVec.msb_eq_getLsbD_last]
    have e : x.back?.getD 0 = x[x.size - 1]! := by rw [get_def, Array.back?]
    rw [e]; exact this

/-- The quotient truncated towards zero and the remainder with the sign
of the dividend, or unsigned ones (11.4.3). -/
theorem divmod_ok {g : Aig} (wf : g.WF) {x y : Bits} {v u : BitVec w} (signed : Bool) (h0 : u ≠ 0#w)
    (hx : RepV env g x v) (hy : RepV env g y u) :
    Ok (Bits.divmod x y signed) g fun z g' =>
      RepV env g' z.1 (if signed then v.sdiv u else v / u) ∧
      RepV env g' z.2 (if signed then v.srem u else v % u) := by
  unfold Bits.divmod
  cases signed with
  | false => simpa using udivmod_ok wf h0 hx hy
  | true =>
    by_cases he : x.isEmpty = true
    · have : w = 0 := by have := hx.1; simp at he; simp [he] at this; exact this.symm
      subst this
      exact absurd (BitVec.eq_nil u) (by simpa using h0)
    simp only [Bool.not_true, he, Bool.or_self, Bool.false_eq_true, ite_false, ite_true]
    have sx := msb_rep wf hx
    have sy := msb_rep wf hy
    refine Ok.bind (neg_ok wf hx) fun nx g1 w1 e1 h1 => ?_
    refine Ok.bind (ite_ok w1 (sx.ext e1) h1 (hx.ext e1)) fun ax g2 w2 e2 h2 => ?_
    have e12 := e1.trans e2
    refine Ok.bind (neg_ok w2 (hy.ext e12)) fun ny g3 w3 e3 h3 => ?_
    have e13 := e12.trans e3
    refine Ok.bind (ite_ok w3 (sy.ext e13) h3 (hy.ext e13)) fun ay g4 w4 e4 h4 => ?_
    have e14 := e13.trans e4
    have hn : (if u.msb = true then -u else u) ≠ 0#w := by
      split
      · intro h; exact h0 (by simpa using congrArg (- ·) h)
      · exact h0
    refine Ok.bind (udivmod_ok w4 hn ((h2.ext e3).ext e4) h4) fun z g5 w5 e5 ⟨hq, hr⟩ => ?_
    have e15 := e14.trans e5
    refine Ok.bind (mkXor_ok w5 (sx.ext e15) (sy.ext e15)) fun s g6 w6 e6 hs => ?_
    refine Ok.bind (neg_ok w6 (hq.ext e6)) fun nq g7 w7 e7 h7 => ?_
    refine Ok.bind (ite_ok w7 (hs.ext e7) h7 ((hq.ext e6).ext e7)) fun q g8 w8 e8 h8 => ?_
    have e58 := (e6.trans e7).trans e8
    refine Ok.bind (neg_ok w8 (hr.ext e58)) fun nr g9 w9 e9 h9 => ?_
    refine Ok.bind (ite_ok w9 (((sx.ext e15).ext e58).ext e9) h9 ((hr.ext e58).ext e9))
      fun r g10 w10 e10 h10 => ?_
    refine Ok.pure w10 ⟨((h8.ext e9).ext e10).cast ?_, h10.cast ?_⟩
    · rw [BitVec.sdiv_eq]; cases v.msb <;> cases u.msb <;> simp
    · rw [BitVec.srem_eq]; cases v.msb <;> cases u.msb <;> simp

/-! ### Shifts -/

/-- Bit `i` of a vector with the bits `v`, shifted by `s`. -/
def shiftBit (w : Nat) (left fill : Bool) (v : Nat → Bool) (s i : Nat) : Bool :=
  if left then (if i < s then fill else v (i - s)) else (if i + s < w then v (i + s) else fill)

theorem shiftBit_add (w : Nat) (left fill : Bool) (v : Nat → Bool) (s d i : Nat) :
    shiftBit w left fill (shiftBit w left fill v s) d i = shiftBit w left fill v (s + d) i := by
  unfold shiftBit
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    by_cases h1 : i + d < w
    · simp only [h1, ite_true]
      by_cases h2 : i + d + s < w
      · simp only [h2, ite_true, show i + (s + d) < w by omega]; congr 1; omega
      · simp only [h2, ite_false, show ¬ i + (s + d) < w by omega]
    · simp only [h1, ite_false, show ¬ i + (s + d) < w by omega]
  · simp only [ite_true]
    by_cases h1 : i < d
    · simp only [h1, ite_true, show i < s + d by omega]
    · simp only [h1, ite_false]
      by_cases h2 : i - d < s
      · simp only [h2, ite_true, show i < s + d by omega]
      · simp only [h2, ite_false, show ¬ i < s + d by omega]; congr 1; omega

theorem shift_ok {g : Aig} (wf : g.WF) {x n : Bits} {v : BitVec w} {m : BitVec k} (left : Bool)
    {fill : Nat} {f : Bool} (hx : RepV env g x v) (hn : RepV env g n m) (hf : Rep env g fill f) :
    Ok (Bits.shift x n left fill) g fun z g' =>
      RepF env g' z w (shiftBit w left f (fun i => v.getLsbD i) m.toNat) := by
  have hs := hx.1
  subst hs
  have hns := hn.1
  subst hns
  unfold Bits.shift
  refine Ok.bind (Ok.loop (I := fun k s g' => ∃ a b,
    RepF env g' s.1 x.size (shiftBit x.size left f (fun i => v.getLsbD i) a) ∧ Rep env g' s.2 b ∧
    (b = false → a = m.toNat % 2 ^ k) ∧ (b = true → x.size ≤ m.toNat % 2 ^ k)) wf ?_ ?_) ?_
  · refine ⟨0, false, ⟨rfl, fun i hi => (hx.2 i hi).congr ?_⟩, rep_false wf, by simp [Nat.mod_one], by simp⟩
    unfold shiftBit; cases left <;> simp [hi]
  · rintro k ⟨x', big⟩ g' hk w' e ⟨a, b, hx', hb, h1, h2⟩
    have bit := mod_succ m k
    have hnk := (hn.2 k hk).ext e
    by_cases hw' : 2 ^ min k 64 ≥ x.size
    · simp only [hw', ite_true]
      have hw : x.size ≤ 2 ^ k :=
        Nat.le_trans hw' (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
      refine Ok.bind (mkOr_ok w' hb hnk) fun l g1 w1 e1 hl => Ok.pure w1 ⟨a, _, hx'.ext e1, hl, ?_, ?_⟩
      · intro h
        simp only [Bool.or_eq_false_iff] at h
        rw [bit, h.2, h1 h.1]; simp
      · intro h
        rw [bit]
        rcases Bool.or_eq_true_iff.1 h with h | h
        · have := h2 h; omega
        · rw [h]; simp; omega
    · simp only [hw', ite_false]
      have hy : RepF env g' ((Array.range x.size).map fun i =>
          if left then (if i < 2 ^ k then fill else x'[i - 2 ^ k]!)
          else (if i + 2 ^ k < x.size then x'[i + 2 ^ k]! else fill)) x.size
          (shiftBit x.size left f (shiftBit x.size left f (fun i => v.getLsbD i) a) (2 ^ k)) := by
        refine ⟨by simp, fun i hi => ?_⟩
        simp only [getElem!_def, Array.getElem?_map, Array.getElem?_range, hi, ite_true, Option.map_some]
        simp only [← getElem!_def]
        rw [shiftBit]
        cases left
        · simp only [Bool.false_eq_true, ite_false]
          split
          · rename_i h; exact hx'.2 _ h
          · exact hf.ext e
        · simp only [ite_true]
          split
          · exact hf.ext e
          · exact hx'.2 _ (by omega)
      have hz : Ok (Bits.ite n[k]! ((Array.range x.size).map fun i =>
          if left then (if i < 2 ^ k then fill else x'[i - 2 ^ k]!)
          else (if i + 2 ^ k < x.size then x'[i + 2 ^ k]! else fill)) x') g' fun z g'' =>
          RepF env g'' z x.size (fun i => if m.getLsbD k then
            shiftBit x.size left f (shiftBit x.size left f (fun i => v.getLsbD i) a) (2 ^ k) i
            else shiftBit x.size left f (fun i => v.getLsbD i) a i) := by
        have := build_ok w' (n := x.size) (f := fun i => mkIte n[k]! (((Array.range x.size).map fun i =>
          if left then (if i < 2 ^ k then fill else x'[i - 2 ^ k]!)
          else (if i + 2 ^ k < x.size then x'[i + 2 ^ k]! else fill)) : Bits)[i]! x'[i]!)
          fun i g'' hi w'' e'' => mkIte_ok w'' (hnk.ext e'') ((hy.2 i hi).ext e'') ((hx'.2 i hi).ext e'')
        unfold Bits.ite Bits.zipM
        rw [hy.1]
        exact this
      refine Ok.bind hz fun z g1 w1 e1 hz => Ok.pure w1
        ⟨if m.getLsbD k then a + 2 ^ k else a, b, ⟨hz.1, fun i hi => (hz.2 i hi).congr ?_⟩, hb.ext e1, ?_, ?_⟩
      · cases m.getLsbD k
        · simp
        · simp only [ite_true]; exact shiftBit_add _ _ _ _ _ _ _
      · intro h
        rw [bit, h1 h]
        cases m.getLsbD k <;> simp
      · intro h; have := h2 h; omega
  · rintro ⟨x', big⟩ g' w' e ⟨a, b, hx', hb, h1, h2⟩
    rw [Nat.mod_eq_of_lt m.isLt] at h1 h2
    have := build_ok w' (n := x.size) (f := fun i => mkIte big (Array.replicate x.size fill)[i]! x'[i]!)
      (v := shiftBit x.size left f (fun i => v.getLsbD i) m.toNat)
      fun i g'' hi w'' e'' => by
        have hr : (Array.replicate x.size fill)[i]! = fill := by simp [hi]
        rw [hr]
        refine (mkIte_ok w'' (hb.ext e'') ((hf.ext e).ext e'') ((hx'.2 i hi).ext e'')).mono
          fun _ _ _ _ h => h.congr ?_
        cases b
        · simp [h1 rfl]
        · have := h2 rfl
          simp only [ite_true, shiftBit]
          cases left
          · simp only [Bool.false_eq_true, ite_false, show ¬ i + m.toNat < x.size by omega]
          · simp only [ite_true, show i < m.toNat by omega]
    show Ok (Bits.ite big (Array.replicate x.size fill) x') g' _
    unfold Bits.ite Bits.zipM
    rw [Array.size_replicate]
    exact this

theorem shl_ok {g : Aig} (wf : g.WF) {x n : Bits} {v : BitVec w} {m : BitVec k}
    (hx : RepV env g x v) (hn : RepV env g n m) :
    Ok (Bits.shift x n true 0) g fun z g' => RepV env g' z (v <<< m.toNat) :=
  (shift_ok wf true hx hn (rep_false wf)).mono fun _ _ _ _ h => h.toV fun i hi => by
    rw [BitVec.getLsbD_shiftLeft]
    simp only [shiftBit, ite_true]
    by_cases h : i < m.toNat <;> simp [h, hi]

theorem shr_ok {g : Aig} (wf : g.WF) {x n : Bits} {v : BitVec w} {m : BitVec k}
    (hx : RepV env g x v) (hn : RepV env g n m) :
    Ok (Bits.shift x n false 0) g fun z g' => RepV env g' z (v >>> m.toNat) :=
  (shift_ok wf false hx hn (rep_false wf)).mono fun _ _ _ _ h => h.toV fun i hi => by
    rw [BitVec.getLsbD_ushiftRight, Nat.add_comm]
    simp only [shiftBit, Bool.false_eq_true, ite_false]
    split
    · rfl
    · rename_i h; exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

theorem ashr_ok {g : Aig} (wf : g.WF) {x n : Bits} {v : BitVec w} {m : BitVec k}
    (hx : RepV env g x v) (hn : RepV env g n m) :
    Ok (Bits.shift x n false (x.back?.getD 0)) g fun z g' => RepV env g' z (v.sshiftRight m.toNat) :=
  (shift_ok wf false hx hn (msb_rep wf hx)).mono fun _ _ _ _ h => h.toV fun i hi => by
    rw [BitVec.getLsbD_sshiftRight, Nat.add_comm m.toNat i]
    simp [shiftBit, Nat.not_le.2 hi]

/-! ### Width and number of ones -/

theorem resize_rep {g : Aig} (wf : g.WF) {x : Bits} {v : BitVec w} (n : Nat) (signed : Bool)
    (h : RepV env g x v) :
    RepV env g (Bits.resize x n signed) (if signed then v.signExtend n else v.setWidth n) := by
  have hs := h.1
  subst hs
  unfold Bits.resize
  split
  · rename_i hn
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have : (x.extract 0 n)[i]! = x[i]! := by
      rw [get_def, get_def, Array.getElem?_extract, ite_eq_left (by omega), Nat.zero_add]
    rw [this]
    exact (h.2 i (by omega)).congr (by
      cases signed <;> simp [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, show i < x.size by omega, -BitVec.getLsbD_eq_getElem])
  · rename_i hn
    refine ⟨by simp; omega, fun i hi => ?_⟩
    by_cases hx : i < x.size
    · have : (x ++ Array.replicate (n - x.size) (if signed then x.back?.getD 0 else 0))[i]! = x[i]! := by
        simp [getElem!_def, Array.getElem?_append, hx]
      rw [this]
      exact (h.2 i hx).congr (by
        cases signed <;> simp [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, hx, -BitVec.getLsbD_eq_getElem])
    · have : (x ++ Array.replicate (n - x.size) (if signed then x.back?.getD 0 else 0))[i]!
          = if signed then x.back?.getD 0 else 0 := by
        simp [getElem!_def, Array.getElem?_append, hx, show i - x.size < n - x.size by omega]
      rw [this]
      cases signed
      · exact (rep_false wf).congr (by simp [BitVec.getLsbD_setWidth, Nat.not_lt.1 hx])
      · exact (msb_rep wf h).congr (by simp [BitVec.getLsbD_signExtend, hi, hx, -BitVec.getLsbD_eq_getElem])

theorem foldr_testBit (ls : List Nat) (h : ∀ l, l ∈ ls → l ≤ 1) (i : Nat) :
    (ls.foldr (fun b n => 2 * n + b) 0).testBit i = (ls[i]?.getD 0 == 1) := by
  induction ls generalizing i with
  | nil => simp
  | cons l ls ih =>
    have hl : l = (l == 1).toNat := by
      have : l = 0 ∨ l = 1 := by have := h l (by simp); omega
      rcases this with rfl | rfl <;> rfl
    rw [List.foldr_cons]
    generalize hn : ls.foldr (fun b n => 2 * n + b) 0 = n at ih
    rw [hl, testBit_shift1]
    cases i with
    | zero => cases l == 1 <;> simp
    | succ i => simpa using ih (fun l hm => h l (by simp [hm])) i

/-- The value of a constant vector. -/
theorem const_rep {g : Aig} {x : Bits} {v : BitVec w} {n : Nat} (hx : RepV env g x v)
    (h : Bits.const? x = some n) : v.toNat = n := by
  unfold Bits.const? at h
  split at h
  · rename_i hc
    cases h
    have hc : ∀ l, l ∈ x.toList → l ≤ 1 := by
      intro l hl; simpa using Array.all_eq_true'.1 hc l (by simpa using hl)
    apply Nat.eq_of_testBit_eq; intro i
    rw [← Array.foldr_toList, foldr_testBit _ hc]
    show v.getLsbD i = _
    have e : x.toList[i]?.getD 0 = x[i]! := by rw [get_def, Array.getElem?_toList]
    rw [e]
    by_cases hi : i < w
    · refine const_le (hx.2 i hi) (hc _ ?_)
      have := hx.1
      rw [← e, List.getElem?_eq_getElem (by simp; omega)]
      simp
    · rw [get_def, Array.getElem?_eq_none (by have := hx.1; omega)]
      simp [Nat.not_lt.1 hi]
  · cases h

/-- The number of ones of the first `n` bits. -/
def ones (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => ones f n + (f n).toNat

theorem count_ok {g : Aig} (wf : g.WF) {x : Bits} {v : BitVec w} (n : Nat) (hx : RepV env g x v) :
    Ok (Bits.count x n) g fun z g' => RepV env g' z (BitVec.ofNat n (ones (fun i => v.getLsbD i) w)) := by
  have hs := hx.1
  subst hs
  refine Ok.loop (I := fun i acc g' => RepV env g' acc (BitVec.ofNat n (ones (fun i => v.getLsbD i) i)))
    wf (ofNat_rep wf _ _) fun i acc g' hi w' e ha => ?_
  refine (addc_ok w' ha (ofNat_rep w' n 0) ((hx.2 i hi).ext e)).mono fun _ _ _ _ h => h.cast ?_
  apply BitVec.eq_of_toNat_eq
  simp only [ones]
  cases v.getLsbD i <;> simp [BitVec.toNat_add, BitVec.toNat_ofNat]

/-! ### Conjunction and disjunction of all bits -/

theorem fold_ok {g : Aig} {f : Nat → Nat → GM Nat} {k : Bool → Bool → Bool} (wf : g.WF)
    (hf : ∀ {g' a b p q}, g'.WF → Rep env g' a p → Rep env g' b q →
      Ok (f a b) g' fun l g'' => Rep env g'' l (k p q))
    (ls : List Nat) (hl : ∀ l ∈ ls, l / 2 < g.nodes.size) {a : Nat} {p : Bool} (ha : Rep env g a p) :
    Ok (ls.foldlM f a) g fun l g' => Rep env g' l (ls.foldl (fun b l => k b (litv (g.val env) l)) p) := by
  suffices ∀ (ls : List Nat) g' a p, g'.WF → g.Ext g' → (∀ l ∈ ls, l / 2 < g.nodes.size) → Rep env g' a p →
      Ok (ls.foldlM f a) g' fun l g'' => Rep env g'' l (ls.foldl (fun b l => k b (litv (g.val env) l)) p) from
    this ls g a p wf (.refl g) hl ha
  intro ls
  induction ls with
  | nil => intro g' a p w' _ _ h; exact Ok.pure w' h
  | cons l ls ih =>
    intro g' a p w' e hl h
    rw [List.foldlM_cons]
    have hl' : Rep env g' l (litv (g.val env) l) := Rep.ext ⟨hl l (by simp), rfl⟩ e
    exact Ok.bind (hf w' h hl') fun a' g'' w'' e' h' =>
      ih g'' a' _ w'' (e.trans e') (fun l hm => hl l (by simp [hm])) h'

theorem foldl_and (τ : Nat → Bool) (ls : List Nat) (p : Bool) :
    ls.foldl (fun b l => b && litv τ l) p = (p && ls.all (litv τ)) := by
  induction ls generalizing p with
  | nil => simp
  | cons l ls ih => simp [ih, Bool.and_assoc]

theorem foldl_or (τ : Nat → Bool) (ls : List Nat) (p : Bool) :
    ls.foldl (fun b l => b || litv τ l) p = (p || ls.any (litv τ)) := by
  induction ls generalizing p with
  | nil => simp
  | cons l ls ih => simp [ih, Bool.or_assoc]

theorem andAll_ok {g : Aig} (wf : g.WF) (ls : Array Nat) (hl : ∀ l ∈ ls, l / 2 < g.nodes.size) :
    Ok (andAll ls) g fun l g' => Rep env g' l (ls.all (litv (g.val env))) := by
  unfold andAll
  rw [← Array.foldlM_toList]
  exact (fold_ok (k := (· && ·)) wf (fun w a b => mkAnd_ok w a b) ls.toList (by simpa using hl)
    (rep_true wf)).mono fun _ _ _ _ h => h.congr (by rw [foldl_and]; simp)

theorem orAll_ok {g : Aig} (wf : g.WF) (ls : Array Nat) (hl : ∀ l ∈ ls, l / 2 < g.nodes.size) :
    Ok (orAll ls) g fun l g' => Rep env g' l (ls.any (litv (g.val env))) := by
  unfold orAll
  rw [← Array.foldlM_toList]
  exact (fold_ok (k := (· || ·)) wf (fun w a b => mkOr_ok w a b) ls.toList (by simpa using hl)
    (rep_false wf)).mono fun _ _ _ _ h => h.congr (by rw [foldl_or]; simp)

end
end SV.Sim.Rand
