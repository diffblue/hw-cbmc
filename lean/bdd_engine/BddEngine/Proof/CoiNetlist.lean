/-
Module: Proofs — cone-of-influence reduction of the netlist

For a netlist over named variables and a set `V` with the properties of
`CoiOK`, the full system and the reduced one (`VarNetlist.reduce`) form a
`CoiSystem` along the projection onto `V` (`coiSystem_netlist`).  Hence the
engine's verdicts on the two agree (`coi_netlist_engine_eq`,
`coi_netlist_engineFG_eq`), and `check_AGp` returns the same result,
including the length of the counterexample (`coi_netlist_checkAGp_eq`).

The two facts behind the bisimulation: a removed latch is unconstrained (no
constraint or TRANS literal mentions it, and its next value is given by its
next-state function), so every reduced successor lifts to a full successor;
and the next-state functions of the latches in `V`, TRANS and the
constraints depend only on `V`, so a full successor projects to a reduced
one.  The dropped initial literals are consistent and mention only removed
variables, so every reduced state extends to a full state that satisfies
them.
-/

import BddEngine.Impl.Coi
import BddEngine.Proof.Coi
import BddEngine.Proof.Netlist

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {X : Type} {A : Type}

section

variable (V : X → Prop)

theorem coiProj_coiExt (v : {x // V x} → Bool) : coiProj V (coiExt V v) = v := by
  funext x
  show (if h : V x.1 then v ⟨x.1, h⟩ else false) = v x
  rw [dite_pos x.2]

theorem coiExt_agree {s : X → Bool} {v : {x // V x} → Bool} (h : coiProj V s = v) :
    ∀ y, V y → s y = coiExt V v y := by
  intro y hy
  show s y = if h : V y then v ⟨y, h⟩ else false
  rw [dite_pos hy, ← h]
  rfl

/-- The valuation that agrees with `v` on `V` and with `s` elsewhere. -/
noncomputable def coiMerge (v : {x // V x} → Bool) (s : X → Bool) : X → Bool :=
  fun y => if h : V y then v ⟨y, h⟩ else s y

theorem coiProj_coiMerge (v : {x // V x} → Bool) (s : X → Bool) :
    coiProj V (coiMerge V v s) = v := by
  funext x
  show (if h : V x.1 then v ⟨x.1, h⟩ else s x.1) = v x
  rw [dite_pos x.2]

theorem depOn_comap {p : StateSet (X → Bool)} (hp : DepOn V p) :
    p = comap (coiProj V) (fun v => p (coiExt V v)) :=
  StateSet.ext fun s => hp s _ (coiExt_agree V rfl)

theorem allOf_map_comap (l : List (StateSet (X → Bool))) (hl : ∀ p ∈ l, DepOn V p) :
    StateSet.allOf l =
      comap (coiProj V) (StateSet.allOf (l.map fun p v => p (coiExt V v))) := by
  apply StateSet.ext
  intro s
  constructor
  · intro hall q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact (hl p hp s _ (coiExt_agree V rfl)).1 (hall p hp)
  · intro hall p hp
    exact (hl p hp s _ (coiExt_agree V rfl)).2 (hall _ (List.mem_map.2 ⟨p, hp, rfl⟩))

end

variable {N : VarNetlist X} {V : X → Prop} {L : A → StateSet (X → Bool)}
  {kept : List (StateSet (X → Bool))} {dropped : List (X × Bool)}

/-- The full transition relation is a functional bisimulation of the reduced
one. -/
theorem coiRel_netlist (hok : CoiOK N V L kept dropped) :
    CoiRel (coiProj V) (netlistR N.system) (netlistR (N.reduce V kept).system) := by
  have hC := allOf_map_comap V N.constraints hok.constraints_dep
  refine ⟨fun v => ⟨coiExt V v, coiProj_coiExt V v⟩, ?_, ?_⟩
  · intro s s' ⟨s₀, hin, hc₀, ⟨hlat, htr⟩, hc'⟩
    refine ⟨coiProj V s₀, fun x hx => hin x.1 hx, ?_, ⟨?_, ?_⟩, ?_⟩
    · exact (Eq.to_iff (congrFun hC s₀)).1 hc₀
    · intro x hx
      show s' x.1 = N.next x.1 (coiExt V (coiProj V s₀))
      rw [hlat x.1 hx]
      exact hok.next_dep x.1 x.2 hx _ _ (coiExt_agree V rfl)
    · intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      exact (hok.trans_dep t₀ ht₀ _ _ _ _ fun y hy =>
        ⟨coiExt_agree V rfl y hy, coiExt_agree V rfl y hy⟩).1 (htr t₀ ht₀)
    · exact (Eq.to_iff (congrFun hC s')).1 hc'
  · intro s v' ⟨v₀, hin, hc₀, ⟨hlat, htr⟩, hc'⟩
    let s₀ := coiMerge V v₀ s
    have hs₀ : coiProj V s₀ = v₀ := coiProj_coiMerge V v₀ s
    let s' : X → Bool := fun y =>
      if h : V y then v' ⟨y, h⟩ else if N.isLatch y then N.next y s₀ else false
    have hs' : coiProj V s' = v' := by
      funext x
      show (if h : V x.1 then v' ⟨x.1, h⟩ else _) = v' x
      rw [dite_pos x.2]
    refine ⟨s', hs', s₀, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      show s y = if h : V y then v₀ ⟨y, h⟩ else s y
      by_cases hv : V y
      · rw [dite_pos hv]; exact hin ⟨y, hv⟩ hy
      · rw [dite_neg hv]
    · refine (Eq.to_iff (congrFun hC s₀)).2 ?_
      show StateSet.allOf (N.constraints.map fun p v => p (coiExt V v)) (coiProj V s₀)
      rw [hs₀]; exact hc₀
    · intro y hy
      by_cases hv : V y
      · show (if h : V y then v' ⟨y, h⟩ else _) = _
        rw [dite_pos hv, hlat ⟨y, hv⟩ hy]
        exact hok.next_dep y hv hy _ _ (fun z hz => (coiExt_agree V hs₀ z hz).symm)
      · show (if h : V y then v' ⟨y, h⟩ else if N.isLatch y then N.next y s₀ else false) = _
        rw [dite_neg hv, ite_yes hy]
    · intro t ht
      exact (hok.trans_dep t ht _ _ _ _ fun y hy =>
        ⟨coiExt_agree V hs₀ y hy, coiExt_agree V hs' y hy⟩).2
        (htr _ (List.mem_map.2 ⟨t, ht, rfl⟩))
    · refine (Eq.to_iff (congrFun hC s')).2 ?_
      show StateSet.allOf (N.constraints.map fun p v => p (coiExt V v)) (coiProj V s')
      rw [hs']; exact hc'

/-- The dropped initial literals, as a set of states. -/
def droppedSet (dropped : List (X × Bool)) : StateSet (X → Bool) :=
  fun s => ∀ d ∈ dropped, s d.1 = d.2

/-- **The full and the reduced netlist form a `CoiSystem`.** -/
theorem coiSystem_netlist (hok : CoiOK N V L kept dropped) :
    CoiSystem (coiProj V) (netlistR N.system) (netlistR (N.reduce V kept).system)
      L (fun a v => L a (coiExt V v)) N.initial N.constraints (validCode N.system)
      (N.reduce V kept).initial (N.reduce V kept).constraints
      (validCode (N.reduce V kept).system) (droppedSet dropped) := by
  have hC := allOf_map_comap V N.constraints hok.constraints_dep
  refine ⟨coiRel_netlist hok, fun a => depOn_comap V (hok.labels_dep a), hC, ?_, ?_, ?_⟩
  · apply StateSet.ext
    intro s
    constructor
    · intro ⟨s₀, hin, hc₀⟩
      exact ⟨coiProj V s₀, fun x hx => hin x.1 hx, (Eq.to_iff (congrFun hC s₀)).1 hc₀⟩
    · intro ⟨v₀, hin, hc₀⟩
      refine ⟨coiMerge V v₀ s, fun y hy => ?_, ?_⟩
      · show s y = if h : V y then v₀ ⟨y, h⟩ else s y
        by_cases hv : V y
        · rw [dite_pos hv]; exact hin ⟨y, hv⟩ hy
        · rw [dite_neg hv]
      · refine (Eq.to_iff (congrFun hC _)).2 ?_
        show StateSet.allOf (N.constraints.map fun p v => p (coiExt V v))
          (coiProj V (coiMerge V v₀ s))
        rw [coiProj_coiMerge]; exact hc₀
  · apply StateSet.ext
    intro s
    rw [hok.initial s]
    show _ ↔ comap (coiProj V) (StateSet.allOf (kept.map fun i v => i (coiExt V v))) s ∧ _
    rw [← allOf_map_comap V kept hok.kept_dep]
    rfl
  · intro v
    let s : X → Bool := fun y =>
      if h : V y then v ⟨y, h⟩ else if hb : ∃ b, (y, b) ∈ dropped then Classical.choose hb
      else false
    refine ⟨s, ?_, ?_⟩
    · funext x
      show (if h : V x.1 then v ⟨x.1, h⟩ else _) = v x
      rw [dite_pos x.2]
    · intro d hd
      have hb : ∃ b, (d.1, b) ∈ dropped := ⟨d.2, hd⟩
      show (if h : V d.1 then v ⟨d.1, h⟩ else
        if hb : ∃ b, (d.1, b) ∈ dropped then Classical.choose hb else false) = d.2
      rw [dite_neg (hok.dropped_out d hd), dite_pos hb]
      exact hok.dropped_consistent _ (Classical.choose_spec hb) d hd rfl

variable [Enumerated (X → Bool)] [Enumerated ({x // V x} → Bool)]

/-- **Cone of influence preserves the verdict of the engine**, for every
property (CTL or top-level `AG p`, whose atomic propositions depend on `V`
only), including the dead-end check, for every choice of directions and
`restrict_care` on either side. -/
theorem coi_netlist_engine_eq (hok : CoiOK N V L kept dropped)
    (ch : AGpChoices (X → Bool)) (chv : AGpChoices ({x // V x} → Bool))
    (b : Bool) (φ : Formula A) :
    engine (netlistR N.system) L N.initial N.constraints (validCode N.system) ch b φ =
      engine (netlistR (N.reduce V kept).system) (fun a v => L a (coiExt V v))
        (N.reduce V kept).initial (N.reduce V kept).constraints
        (validCode (N.reduce V kept).system) chv b φ :=
  coi_engine_eq (coiSystem_netlist hok) ch chv b φ

/-- **The same for `F G p` and its conjunctions with CTL.** -/
theorem coi_netlist_engineFG_eq (hok : CoiOK N V L kept dropped) (items : List (FGItem A)) :
    engineFG (netlistR N.system) L N.initial N.constraints (validCode N.system) items =
      engineFG (netlistR (N.reduce V kept).system) (fun a v => L a (coiExt V v))
        (N.reduce V kept).initial (N.reduce V kept).constraints
        (validCode (N.reduce V kept).system) items :=
  coi_engineFG_eq (coiSystem_netlist hok) items

/-- **`check_AGp` returns the same result**, so `found(k)` reports the same
`k`, the number of states of the shortest counterexample. -/
theorem coi_netlist_checkAGp_eq (hok : CoiOK N V L kept dropped)
    (ch : AGpChoices (X → Bool)) (chv : AGpChoices ({x // V x} → Bool)) (p : Formula A) :
    checkAGp (netlistR N.system) L N.initial N.constraints ch p =
      checkAGp (netlistR (N.reduce V kept).system) (fun a v => L a (coiExt V v))
        (N.reduce V kept).initial (N.reduce V kept).constraints chv p :=
  coi_checkAGp_eq (coiSystem_netlist hok) ch chv p

/-- **The dead-end check gives the same answer.** -/
theorem coi_netlist_deadEndReachable_iff (hok : CoiOK N V L kept dropped) :
    deadEndReachableCode (netlistR N.system) (validCode N.system) N.initial N.constraints ↔
      deadEndReachableCode (netlistR (N.reduce V kept).system)
        (validCode (N.reduce V kept).system) (N.reduce V kept).initial
        (N.reduce V kept).constraints :=
  coi_deadEndReachable_iff (coiSystem_netlist hok)

end BddEngine
