/-
Module: the explicit graph represents the model

`Proof/Explicit.lean` proves the checker correct on its graph; this file
proves that the graph that `build` makes is the model's: its states are the
model's states that satisfy `INVAR` (`exists_rep`, `lift_invar`), its
initial states and edges are the model's (`lift_initial`, `lift_trans`,
`succ_of_trans`), and `cls` relates the states that agree on the `VAR`s
(`mem_cls`).  This needs the model to be well formed (`Model.WellFormed`):
the variables have distinct names, and the constraints and properties only
read variables of the model.  `Proof/Verdict.lean` puts it together.
-/

import SmvFrontend.Proof.Explicit

namespace Smv
open Explicit


mutual
/-- every variable that `e` reads is in `N`, including inside defines -/
def TExpr.scoped (N : List String) : TExpr → Bool
  | .const .. => true
  | .var x _ _ => N.contains x
  | .define _ _ b => b.scoped N
  | .app _ args _ => TExpr.scopedList N args
  | .typecast e _ => e.scoped N
  | .cases cs _ => TExpr.scopedCases N cs
def TExpr.scopedList (N : List String) : List TExpr → Bool
  | [] => true
  | e :: es => e.scoped N && TExpr.scopedList N es
def TExpr.scopedCases (N : List String) : List (TExpr × TExpr) → Bool
  | [] => true
  | (c, v) :: cs => c.scoped N && v.scoped N && TExpr.scopedCases N cs
end

/-- two environments that agree on `N` -/
def Env.Agree (N : List String) (ρ ρ' : Env) : Prop :=
  ∀ x ∈ N, ρ.cur x = ρ'.cur x ∧ ρ.nxt x = ρ'.nxt x

mutual
theorem eval_congr {N : List String} {ρ ρ' : Env} (h : Env.Agree N ρ ρ') :
    ∀ e : TExpr, e.scoped N = true → eval ρ e = eval ρ' e
  | .const .., _ => by simp [eval]
  | .var x false _, hs => by
    simp [TExpr.scoped] at hs; simp [eval, (h x hs).1]
  | .var x true _, hs => by
    simp [TExpr.scoped] at hs; simp [eval, (h x hs).2]
  | .define _ _ b, hs => by
    simp only [TExpr.scoped] at hs; simp only [eval]; exact eval_congr h b hs
  | .typecast e t, hs => by
    simp only [TExpr.scoped] at hs; simp only [eval]; rw [eval_congr h e hs]
  | .cases cs t, hs => by
    simp only [TExpr.scoped] at hs; simp only [eval]; exact evalCases_congr h cs hs
  | .app op args t, hs => by
    simp only [TExpr.scoped] at hs
    have hl := evalList_congr h args hs
    cases op
    case and => simp only [eval]; exact evalAnd_congr h args hs
    case or => simp only [eval]; exact evalOr_congr h args hs
    case implies =>
      match args, hs, hl with
      | [a, b], hs, _ =>
        simp only [TExpr.scopedList, Bool.and_eq_true] at hs
        simp only [eval]; rw [eval_congr h a hs.1, eval_congr h b hs.2.1]
      | [], _, hl | [_], _, hl | _ :: _ :: _ :: _, _, hl => simp only [eval]; rw [hl]
    case ite =>
      match args, hs, hl with
      | [c, a, b], hs, _ =>
        simp only [TExpr.scopedList, Bool.and_eq_true] at hs
        simp only [eval]
        rw [eval_congr h c hs.1, eval_congr h a hs.2.1, eval_congr h b hs.2.2.1]
      | [], _, hl | [_], _, hl | [_, _], _, hl | _ :: _ :: _ :: _ :: _, _, hl =>
        simp only [eval]; rw [hl]
    all_goals (simp only [eval]; rw [hl])
theorem evalList_congr {N : List String} {ρ ρ' : Env} (h : Env.Agree N ρ ρ') :
    ∀ es : List TExpr, TExpr.scopedList N es = true → evalList ρ es = evalList ρ' es
  | [], _ => by simp [evalList]
  | e :: es, hs => by
    simp only [TExpr.scopedList, Bool.and_eq_true] at hs
    simp only [evalList]; rw [eval_congr h e hs.1, evalList_congr h es hs.2]
theorem evalAnd_congr {N : List String} {ρ ρ' : Env} (h : Env.Agree N ρ ρ') :
    ∀ es : List TExpr, TExpr.scopedList N es = true → evalAnd ρ es = evalAnd ρ' es
  | [], _ => by simp [evalAnd]
  | e :: es, hs => by
    simp only [TExpr.scopedList, Bool.and_eq_true] at hs
    simp only [evalAnd]; rw [eval_congr h e hs.1, evalAnd_congr h es hs.2]
theorem evalOr_congr {N : List String} {ρ ρ' : Env} (h : Env.Agree N ρ ρ') :
    ∀ es : List TExpr, TExpr.scopedList N es = true → evalOr ρ es = evalOr ρ' es
  | [], _ => by simp [evalOr]
  | e :: es, hs => by
    simp only [TExpr.scopedList, Bool.and_eq_true] at hs
    simp only [evalOr]; rw [eval_congr h e hs.1, evalOr_congr h es hs.2]
theorem evalCases_congr {N : List String} {ρ ρ' : Env} (h : Env.Agree N ρ ρ') :
    ∀ cs : List (TExpr × TExpr), TExpr.scopedCases N cs = true →
      evalCases ρ cs = evalCases ρ' cs
  | [], _ => by simp [evalCases]
  | (c, v) :: cs, hs => by
    simp only [TExpr.scopedCases, Bool.and_eq_true] at hs
    simp only [evalCases]
    rw [eval_congr h c hs.1.1, eval_congr h v hs.1.2, evalCases_congr h cs hs.2]
end


/-! ## Lookup -/

theorem lookup_zip_map {N : List String} (f : String → Value) {x : String} (hx : x ∈ N) :
    List.lookup x (N.zip (N.map f)) = some (f x) := by
  induction N with
  | nil => simp at hx
  | cons y N ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases h : x = y
    · subst h; simp
    · have : (x == y) = false := by simpa using h
      rw [this]
      exact ih (by simpa [h] using hx)

theorem lookup_zip_none {N : List String} (vs : List Value) {x : String} (hx : x ∉ N) :
    List.lookup x (N.zip vs) = none := by
  induction N generalizing vs with
  | nil => simp
  | cons y N ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      simp only [List.zip_cons_cons, List.lookup_cons]
      have h1 : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
      have : (x == y) = false := by simpa using h1
      rw [this]
      exact ih vs (fun h => hx (List.mem_cons_of_mem _ h))

theorem lookup_zip_idx {N : List String} (hN : N.Nodup) {vs : List Value}
    (hl : vs.length = N.length) {i : Nat} (hi : i < N.length) :
    List.lookup N[i] (N.zip vs) = some vs[i] := by
  induction N generalizing vs i with
  | nil => simp at hi
  | cons y N ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.zip_cons_cons, List.lookup_cons]
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < N.length := by simp at hi; omega
        have hy : N[i] ≠ y := by
          intro h; exact (List.nodup_cons.mp hN).1 (h ▸ List.getElem_mem _)
        have : (N[i] == y) = false := by simpa using hy
        simp only [List.getElem_cons_succ, this]
        exact ih (List.nodup_cons.mp hN).2 (by simpa using hl) (by simpa using hi)

/-! ## Domains -/

theorem prod_mem (d : List Value) : ∀ (m : Nat) (vs : List Value),
    vs ∈ Ty.domain.prod d m ↔ vs.length = m ∧ ∀ v ∈ vs, v ∈ d := by
  intro m
  induction m with
  | zero => intro vs; cases vs <;> simp [Ty.domain.prod]
  | succ m ih =>
    intro vs
    cases vs with
    | nil => simp [Ty.domain.prod]
    | cons v vs =>
      simp only [Ty.domain.prod, List.mem_flatMap, List.mem_map, List.length_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨ws, hws, w, hw, heq⟩
        injection heq with h1 h2
        subst h1; subst h2
        have := (ih ws).mp hws
        exact ⟨by omega, hw, this.2⟩
      · rintro ⟨hl, hv, hvs⟩
        exact ⟨vs, (ih vs).mpr ⟨by omega, hvs⟩, v, hv, rfl⟩

/-- the domain lists exactly the values of the type -/
theorem domain_mem (limit : Nat) : ∀ (t : Ty) (d : List Value), t.domain limit = some d →
    ∀ v, v ∈ d ↔ t.has v = true := by
  intro t
  induction t with
  | bool => intro d h v; simp [Ty.domain] at h; subst h; cases v <;> simp [Ty.has]
  | range lo hi =>
    intro d h v
    simp only [Ty.domain] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      cases v <;> simp [Ty.has]
      rename_i i
      constructor
      · rintro ⟨k, hk, hki⟩; omega
      · intro ⟨h1, h2⟩; exact ⟨(i - lo).toNat, by omega, by omega⟩
    · simp at h
  | enum es =>
    intro d h v; simp only [Ty.domain, Option.some.injEq] at h; subst h
    cases v <;> simp [Ty.has]
  | word sg w =>
    intro d h v
    simp only [Ty.domain] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      cases v <;> simp [Ty.has]
      constructor
      · rintro ⟨k, hk, rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hk⟩
      · rintro ⟨⟨rfl, rfl⟩, hk⟩; exact ⟨_, hk, rfl, rfl, rfl⟩
    · simp at h
  | array lo hi t ih =>
    intro d h v
    simp only [Ty.domain] at h
    cases hd : t.domain limit with
    | none => rw [hd] at h; simp at h
    | some d' =>
      rw [hd] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        cases v with
        | array lo' vs =>
          simp only [List.mem_map, Ty.has, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
          constructor
          · rintro ⟨ws, hws, heq⟩
            injection heq with h1 h2; subst h1; subst h2
            have := (prod_mem d' _ ws).mp hws
            exact ⟨⟨rfl, this.1⟩, fun v hv => (ih d' hd v).mp (this.2 v hv)⟩
          · rintro ⟨⟨rfl, hl⟩, hall⟩
            exact ⟨vs, (prod_mem d' _ vs).mpr ⟨hl, fun v hv => (ih d' hd v).mpr (hall v hv)⟩, rfl⟩
        | _ => simp [Ty.has]
      · simp at h
  | set t _ => intro d h; simp [Ty.domain] at h
  | natural => intro d h; simp [Ty.domain] at h
  | inst m => intro d h; simp [Ty.domain] at h


theorem product_mem : ∀ (ds : List (List Value)) (vs : List Value),
    vs ∈ product ds ↔ vs.length = ds.length ∧
      ∀ i (h1 : i < vs.length) (h2 : i < ds.length), vs[i] ∈ ds[i] := by
  intro ds
  induction ds with
  | nil => intro vs; cases vs <;> simp [product]
  | cons d ds ih =>
    intro vs
    cases vs with
    | nil => simp [product]
    | cons v vs =>
      simp only [product, List.mem_flatMap, List.mem_map, List.length_cons]
      constructor
      · rintro ⟨ws, hws, w, hw, heq⟩
        injection heq with h1 h2; subst h1; subst h2
        obtain ⟨hl, hall⟩ := (ih ws).mp hws
        refine ⟨by omega, fun i h1 h2 => ?_⟩
        cases i with
        | zero => simpa using hw
        | succ i => simpa using hall i (by simpa using h1) (by simpa using h2)
      · rintro ⟨hl, hall⟩
        refine ⟨vs, (ih vs).mpr ⟨by omega, fun i h1 h2 => ?_⟩, v, ?_, rfl⟩
        · have := hall (i + 1) (by simpa using h1) (by simpa using h2)
          simpa using this
        · have := hall 0 (by simp) (by simp)
          simpa using this

theorem domains_ok (limit : Nat) : ∀ (vars : List (String × Ty)) (size : Nat)
    (ds : List (List Value)), domains limit vars size = .ok ds →
      ds.length = vars.length ∧
        ∀ i (h1 : i < vars.length) (h2 : i < ds.length), vars[i].2.domain limit = some ds[i] := by
  intro vars
  induction vars with
  | nil => intro size ds h; simp [domains] at h; subst h; simp
  | cons xt vars ih =>
    intro size ds h
    obtain ⟨x, t⟩ := xt
    simp only [domains] at h
    split at h
    · simp at h
    · rename_i d hd
      split at h
      · simp at h
      · cases hr : domains limit vars (size * d.length) with
        | error e => rw [hr] at h; simp [bind, Except.bind] at h
        | ok ds' =>
          rw [hr] at h
          simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨hl, hall⟩ := ih _ _ hr
          refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
          cases i with
          | zero => simpa using hd
          | succ i => simpa using hall i (by simpa using h1) (by simpa using h2)


section
variable (M : Model) (ds : List (List Value))

theorem graphOf_names : (graphOf M ds).names = (M.vars.map (·.1)).toArray := rfl

theorem graphOf_states : (graphOf M ds).states =
    ((product ds).map (·.toArray)).toArray.filter fun s =>
      M.invar.all (holds (env (graphOf M ds).names s none) ·) := rfl

theorem graphOf_initial : (graphOf M ds).initial =
    (graphOf M ds).states.map fun s => M.init.all (holds (env (graphOf M ds).names s none) ·) := rfl

theorem graphOf_succ : (graphOf M ds).succ =
    (graphOf M ds).states.map fun s =>
      (List.range (graphOf M ds).states.size).toArray.filter fun j =>
        M.trans.all (holds (env (graphOf M ds).names s (some (graphOf M ds).states[j]!)) ·) := rfl

theorem graphOf_live : (graphOf M ds).live =
    iterate (fun z => Array.ofFn (n := (graphOf M ds).states.size) fun k =>
        ((graphOf M ds).succ[k.val]!).any (z[·]!))
      (Array.replicate (graphOf M ds).states.size true) ((graphOf M ds).states.size + 1) := rfl

theorem graphOf_cls : (graphOf M ds).cls =
    (graphOf M ds).states.map fun s =>
      (List.range (graphOf M ds).states.size).toArray.filter fun j =>
        sameVars ((graphOf M ds).names.map fun x => M.inputs.contains x) s
          (graphOf M ds).states[j]! := rfl
end

theorem map_get {α β} [Inhabited α] [Inhabited β] {a : Array α} (f : α → β) {k : Nat}
    (hk : k < a.size) : (a.map f)[k]! = f a[k]! := by
  simp [hk]

theorem mem_filter_range {n k : Nat} {p : Nat → Bool} :
    k ∈ ((List.range n).toArray.filter p).toList ↔ k < n ∧ p k = true := by
  simp

theorem ofFn_get {n : Nat} {f : Fin n → Bool} {k : Nat} (hk : k < n) :
    (Array.ofFn f)[k]! = f ⟨k, hk⟩ := by
  simp [hk]

section
variable (M : Model) (ds : List (List Value))
local notation "𝔾" => graphOf M ds

theorem graphOf_succ_lt : ∀ k < (𝔾).states.size, ∀ t ∈ ((𝔾).succ[k]!).toList,
    t < (𝔾).states.size := by
  intro k hk t ht
  rw [graphOf_succ, map_get _ hk] at ht
  exact (mem_filter_range.mp ht).1

/-- the function whose greatest fixed point `live` is -/
def liveF : Sat → Sat := fun z => Array.ofFn (n := (𝔾).states.size) fun k =>
  ((𝔾).succ[k.val]!).any (z[·]!)

theorem liveF_get : ∀ z, ∀ k < (𝔾).states.size,
    (liveF M ds z)[k]! = ((𝔾).succ[k]!).any (z[·]!) := by
  intro z k hk; simp only [liveF, ofFn_get hk]

theorem liveF_mono : Mono (𝔾).states.size (liveF M ds) := by
  refine ⟨fun z _ => by simp [liveF], fun z z' _ _ hle k hk h => ?_⟩
  rw [liveF_get M ds z' k hk, any_iff]; rw [liveF_get M ds z k hk, any_iff] at h
  obtain ⟨t, ht, hzt⟩ := h
  exact ⟨t, ht, hle t (graphOf_succ_lt M ds k hk t ht) hzt⟩

/-- `graphOf` has the properties the checker needs -/
theorem graphOf_ok : (𝔾).OK := by
  have hlive : (𝔾).live =
      iterate (liveF M ds) (Array.replicate (𝔾).states.size true) ((𝔾).states.size + 1) := by
    rw [graphOf_live]; rfl
  refine ⟨graphOf_succ_lt M ds, ?_, ?_, ?_⟩
  · intro k hk t ht
    rw [graphOf_cls, map_get _ hk] at ht
    exact (mem_filter_range.mp ht).1
  · intro k hk
    have hfix : liveF M ds (𝔾).live = (𝔾).live := by
      rw [hlive]
      exact iterate_down (liveF_mono M ds) _ _ (by simp) (fun k hk _ => by simp [hk])
        (by have := count_le (𝔾).states.size (Array.replicate (𝔾).states.size true); omega)
    rw [← liveF_get M ds (𝔾).live k hk, hfix]
  · intro S hS k hSk
    have := iterate_inv (f := liveF M ds) (fun z => ∀ k, S k → z[k]! = true) (by
        intro z hz k hk
        obtain ⟨hk', t, ht, hSt⟩ := hS k hk
        rw [liveF_get M ds z k hk', any_iff]
        exact ⟨t, ht, hz t hSt⟩)
      ((𝔾).states.size + 1) (Array.replicate (𝔾).states.size true)
      (fun k hk => by simp [(hS k hk).1])
    rw [hlive]
    exact this k hSk

end

/-! ## Graph states and model states -/

/-- the names of the variables of the model -/
def Model.names (M : Model) : List String := M.vars.map (·.1)

/-- The variables have distinct names, and the constraints read only
variables of the model -/
structure Model.WellFormed (M : Model) : Prop where
  nodup : M.names.Nodup
  invar : ∀ c ∈ M.invar, c.scoped M.names = true
  init : ∀ c ∈ M.init, c.scoped M.names = true
  trans : ∀ c ∈ M.trans, c.scoped M.names = true

/-- state `s` of the model has the values of state `k` of the graph -/
def Graph.Rep (g : Graph) (s : State) (k : Nat) : Prop :=
  ∀ x ∈ g.names.toList, s x = g.stateOf k x

/-- state `k` of the graph, as a model state that has the values of `j` for
the names that are not variables -/
def Graph.lift (g : Graph) (j : State) (k : Nat) : State :=
  fun x => if x ∈ g.names.toList then g.stateOf k x else j x

theorem lift_rep (g : Graph) (j : State) (k : Nat) : g.Rep (g.lift j k) k := by
  intro x hx; simp [Graph.lift, hx]

theorem holds_congr {N : List String} {ρ ρ' : Env} (h : Env.Agree N ρ ρ') {e : TExpr}
    (he : e.scoped N = true) : holds ρ e = holds ρ' e := by
  simp only [holds, eval_congr h e he]

section
variable {M : Model} {ds : List (List Value)} {limit : Nat}
  (hdl : ds.length = M.vars.length)
  (hdd : ∀ i (h1 : i < M.vars.length) (h2 : i < ds.length),
    M.vars[i].2.domain limit = some ds[i])
  (hwf : M.WellFormed)
local notation "𝔾" => graphOf M ds

theorem graphOf_names_toList : (𝔾).names.toList = M.names := by
  simp [graphOf_names, Model.names]

include hdl hdd

/-- a state of the graph lists a value of each variable's type -/
theorem state_typed {k : Nat} (hk : k < (𝔾).states.size) :
    ((𝔾).states[k]!).size = M.vars.length ∧
      (∀ i (h : i < M.vars.length), M.vars[i].2.has ((𝔾).states[k]!)[i]! = true) ∧
        (M.invar.all (holds (env (𝔾).names (𝔾).states[k]! none) ·)) = true := by
  have hm : (𝔾).states[k]! ∈ (𝔾).states := by
    rw [getElem!_pos (𝔾).states k hk]; exact Array.getElem_mem hk
  generalize (𝔾).states[k]! = x at hm ⊢
  rw [graphOf_states, Array.mem_filter] at hm
  obtain ⟨hmem, hinv⟩ := hm
  simp only [List.mem_toArray, List.mem_map] at hmem
  obtain ⟨vs, hvs, rfl⟩ := hmem
  obtain ⟨hl, hall⟩ := (product_mem ds vs).mp hvs
  refine ⟨by simp [hl, hdl], fun i hi => ?_, hinv⟩
  have hi1 : i < vs.length := by omega
  have := hall i hi1 (by omega)
  have hd := hdd i hi (by omega)
  simp only [List.getElem!_toArray, getElem!_pos vs i hi1]
  exact (domain_mem limit _ _ hd _).mp this

/-- the value of variable `i` in state `k` -/
theorem stateOf_idx (hN : M.names.Nodup) {k : Nat} (hk : k < (𝔾).states.size) {i : Nat}
    (hi : i < M.names.length) :
    (𝔾).stateOf k M.names[i] = some ((𝔾).states[k]!)[i]! := by
  have hs := (state_typed hdl hdd hk).1
  have hl : ((𝔾).states[k]!).toList.length = M.names.length := by
    simp [hs, Model.names]
  simp only [Graph.stateOf, lookupVal, graphOf_names_toList]
  rw [lookup_zip_idx hN hl hi]
  simp [getElem!_pos, show i < ((𝔾).states[k]!).size by simp [Model.names] at hi; omega]

end

theorem stateOf_none {g : Graph} {k : Nat} {x : String} (hx : x ∉ g.names.toList) :
    g.stateOf k x = none := by
  simp only [Graph.stateOf, lookupVal]
  exact lookup_zip_none _ hx

/-- the environment of a single state of the graph -/
theorem agree_at1 {g : Graph} {s : State} {k : Nat} (h : g.Rep s k) :
    Env.Agree g.names.toList (Env.at1 s) (env g.names g.states[k]! none) := by
  intro x hx
  exact ⟨h x hx, rfl⟩

/-- the environment of a step of the graph -/
theorem agree_step {g : Graph} {s s' : State} {a b : Nat} (h : g.Rep s a) (h' : g.Rep s' b) :
    Env.Agree g.names.toList ⟨s, s'⟩ (env g.names g.states[a]! (some g.states[b]!)) := by
  intro x hx
  exact ⟨h x hx, h' x hx⟩

section
variable {M : Model} {ds : List (List Value)} {limit : Nat}
  (hdl : ds.length = M.vars.length)
  (hdd : ∀ i (h1 : i < M.vars.length) (h2 : i < ds.length),
    M.vars[i].2.domain limit = some ds[i])
  (hwf : M.WellFormed)
local notation "𝔾" => graphOf M ds

include hdl hdd hwf

theorem lift_valid (j : State) {k : Nat} (hk : k < (𝔾).states.size) :
    M.Valid ((𝔾).lift j k) := by
  intro x t hxt
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hxt
  have hni : i < M.names.length := by simp [Model.names, hi]
  have hx : M.names[i] = x := by simp [Model.names, hxi]
  have hxN : x ∈ (𝔾).names.toList := by
    rw [graphOf_names_toList, ← hx]; exact List.getElem_mem hni
  refine ⟨((𝔾).states[k]!)[i]!, ?_, ?_⟩
  · simp only [Graph.lift, hxN, ↓reduceIte]
    rw [← hx]; exact stateOf_idx hdl hdd hwf.nodup hk hni
  · have := (state_typed hdl hdd hk).2.1 i hi
    rw [hxi] at this; exact this

theorem lift_invar (j : State) {k : Nat} (hk : k < (𝔾).states.size) :
    M.Invar ((𝔾).lift j k) := by
  intro c hc
  have hall := (state_typed hdl hdd hk).2.2
  rw [List.all_eq_true] at hall
  have := hall c hc
  rw [← holds_congr (agree_at1 (lift_rep _ j k)) (by rw [graphOf_names_toList]; exact hwf.invar c hc)] at this
  exact this

omit hdl hdd in
/-- `INIT` holds in a model state exactly when it holds in its graph state -/
theorem init_iff {s : State} {k : Nat} (hk : k < (𝔾).states.size) (hs : (𝔾).Rep s k) :
    (∀ c ∈ M.init, Holds (Env.at1 s) c) ↔ (𝔾).initial[k]! = true := by
  rw [graphOf_initial, map_get _ hk, List.all_eq_true]
  constructor
  · intro h c hc
    rw [← holds_congr (agree_at1 hs) (by rw [graphOf_names_toList]; exact hwf.init c hc)]
    exact h c hc
  · intro h c hc
    have := h c hc
    rw [← holds_congr (agree_at1 hs) (by rw [graphOf_names_toList]; exact hwf.init c hc)] at this
    exact this

theorem lift_initial (j : State) {k : Nat} (hk : k < (𝔾).states.size)
    (h : (𝔾).initial[k]! = true) : M.Initial ((𝔾).lift j k) :=
  ⟨lift_valid hdl hdd hwf j hk, lift_invar hdl hdd hwf j hk,
    (init_iff hwf hk (lift_rep _ j k)).mpr h⟩

omit hdl hdd hwf in
theorem mem_succ {a t : Nat} (ha : a < (𝔾).states.size) :
    t ∈ ((𝔾).succ[a]!).toList ↔ t < (𝔾).states.size ∧
      M.trans.all (holds (env (𝔾).names (𝔾).states[a]! (some (𝔾).states[t]!)) ·) = true := by
  rw [graphOf_succ, map_get _ ha, mem_filter_range]

omit hdl hdd in
theorem trans_iff {s s' : State} {a b : Nat} (ha : a < (𝔾).states.size)
    (hb : b < (𝔾).states.size) (hs : (𝔾).Rep s a) (hs' : (𝔾).Rep s' b) :
    (∀ c ∈ M.trans, Holds ⟨s, s'⟩ c) ↔ b ∈ ((𝔾).succ[a]!).toList := by
  rw [mem_succ ha, List.all_eq_true]
  constructor
  · intro h
    refine ⟨hb, fun c hc => ?_⟩
    rw [← holds_congr (agree_step hs hs') (by rw [graphOf_names_toList]; exact hwf.trans c hc)]
    exact h c hc
  · rintro ⟨_, h⟩ c hc
    have := h c hc
    rw [← holds_congr (agree_step hs hs') (by rw [graphOf_names_toList]; exact hwf.trans c hc)] at this
    exact this

theorem lift_trans (j j' : State) {a b : Nat} (ha : a < (𝔾).states.size)
    (hab : b ∈ ((𝔾).succ[a]!).toList) : M.Trans ((𝔾).lift j a) ((𝔾).lift j' b) := by
  have hb := graphOf_succ_lt M ds a ha b hab
  exact ⟨lift_valid hdl hdd hwf j ha, lift_valid hdl hdd hwf j' hb,
    lift_invar hdl hdd hwf j ha, lift_invar hdl hdd hwf j' hb,
    (trans_iff hwf ha hb (lift_rep _ j a) (lift_rep _ j' b)).mpr hab⟩

/-- every model state that satisfies `INVAR` is a state of the graph -/
theorem exists_rep {s : State} (hv : M.Valid s) (hi : M.Invar s) :
    ∃ k, k < (𝔾).states.size ∧ (𝔾).Rep s k := by
  have hsome : ∀ x ∈ M.names, ∃ v, s x = some v := by
    intro x hx
    simp only [Model.names, List.mem_map] at hx
    obtain ⟨⟨x', t⟩, hxt, rfl⟩ := hx
    obtain ⟨v, hv, _⟩ := hv x' t hxt
    exact ⟨v, hv⟩
  let vs := M.names.map fun x => (s x).getD default
  have hlook : ∀ x ∈ M.names, List.lookup x (M.names.zip vs) = s x := by
    intro x hx
    rw [lookup_zip_map _ hx]
    obtain ⟨v, hv⟩ := hsome x hx
    simp [hv]
  have hvs : vs ∈ product ds := by
    rw [product_mem]
    refine ⟨by simp [vs, Model.names, hdl], fun i h1 h2 => ?_⟩
    have hi' : i < M.vars.length := by simp [vs, Model.names] at h1; exact h1
    have hd := hdd i hi' h2
    rw [domain_mem limit _ _ hd]
    obtain ⟨v, hsv, hhas⟩ := hv M.vars[i].1 M.vars[i].2 (List.getElem_mem hi')
    simp only [vs, List.getElem_map, Model.names, hsv, Option.getD_some]
    exact hhas
  have hagree : Env.Agree M.names (Env.at1 s) (env (𝔾).names vs.toArray none) := by
    intro x hx
    refine ⟨?_, rfl⟩
    simp only [Env.at1, env, lookupVal, graphOf_names_toList]
    exact (hlook x hx).symm
  have hmem : vs.toArray ∈ (𝔾).states := by
    rw [graphOf_states, Array.mem_filter]
    refine ⟨by simp only [List.mem_toArray, List.mem_map]; exact ⟨vs, hvs, rfl⟩, ?_⟩
    rw [List.all_eq_true]
    intro c hc
    rw [← holds_congr hagree (hwf.invar c hc)]
    exact hi c hc
  obtain ⟨k, hk, hkeq⟩ := Array.mem_iff_getElem.mp hmem
  refine ⟨k, hk, fun x hx => ?_⟩
  rw [graphOf_names_toList] at hx
  simp only [Graph.stateOf, lookupVal, graphOf_names_toList, getElem!_pos (𝔾).states k hk,
    hkeq, List.toList_toArray]
  exact (hlook x hx).symm

omit hdl hdd hwf in
theorem names_get {i : Nat} (hi : i < M.names.length) :
    (𝔾).names[i]! = M.names[i] := by
  have : i < (𝔾).names.size := by rw [graphOf_names]; simpa [Model.names] using hi
  rw [getElem!_pos (𝔾).names i this]
  simp [graphOf_names, Model.names]

theorem mem_cls {k k' : Nat} (hk : k < (𝔾).states.size) :
    k' ∈ ((𝔾).cls[k]!).toList ↔ k' < (𝔾).states.size ∧
      ∀ x ∈ M.names, x ∉ M.inputs → (𝔾).stateOf k' x = (𝔾).stateOf k x := by
  rw [graphOf_cls, map_get _ hk, mem_filter_range]
  apply and_congr_right
  intro hk'
  simp only [sameVars, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  have hsz : ((𝔾).names.map fun x => M.inputs.contains x).size = M.names.length := by
    simp [graphOf_names, Model.names]
  rw [hsz]
  constructor
  · intro h x hx hxi
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [stateOf_idx hdl hdd hwf.nodup hk' hi, stateOf_idx hdl hdd hwf.nodup hk hi]
    rcases h i hi with h | h
    · exfalso; apply hxi
      have : ((𝔾).names.map fun x => M.inputs.contains x)[i]! = M.inputs.contains M.names[i] := by
        rw [map_get _ (by simp [graphOf_names, Model.names] at hi ⊢; exact hi), names_get hi]
      rw [this] at h
      simpa using h
    · rw [(Value.eqb_iff _ _).mp h]
  · intro h i hi
    by_cases hin : M.names[i] ∈ M.inputs
    · left
      rw [map_get _ (by simp [graphOf_names, Model.names] at hi ⊢; exact hi),
        names_get hi]
      simpa using hin
    · right
      have := h _ (List.getElem_mem hi) hin
      rw [stateOf_idx hdl hdd hwf.nodup hk' hi, stateOf_idx hdl hdd hwf.nodup hk hi] at this
      rw [(Value.eqb_iff _ _).mpr (Option.some.inj this).symm]

theorem same_mem_cls {s s' : State} {k k' : Nat} (hk : k < (𝔾).states.size)
    (hk' : k' < (𝔾).states.size) (hs : (𝔾).Rep s k) (hs' : (𝔾).Rep s' k')
    (hsame : M.Same s' s) : k' ∈ ((𝔾).cls[k]!).toList := by
  rw [mem_cls hdl hdd hwf hk]
  refine ⟨hk', fun x hx hxi => ?_⟩
  have hxN : x ∈ (𝔾).names.toList := by rw [graphOf_names_toList]; exact hx
  rw [← hs x hxN, ← hs' x hxN]
  exact hsame x hxi

theorem cls_same {s : State} {k k' : Nat} (hk : k < (𝔾).states.size) (hs : (𝔾).Rep s k)
    (h : k' ∈ ((𝔾).cls[k]!).toList) : M.Same ((𝔾).lift s k') s := by
  intro x hxi
  simp only [Graph.lift]
  split
  · rename_i hxN
    have := ((mem_cls hdl hdd hwf hk).mp h).2 x (by rwa [graphOf_names_toList] at hxN) hxi
    rw [this, hs x hxN]
  · rfl

theorem graph_path {π : Nat → State} (hπ : M.Path π) :
    ∃ p, (𝔾).GPath p ∧ ∀ i, (𝔾).Rep (π i) (p i) ∧ p i < (𝔾).states.size := by
  have hex : ∀ i, ∃ k, k < (𝔾).states.size ∧ (𝔾).Rep (π i) k := fun i =>
    exists_rep hdl hdd hwf (hπ i).1 (hπ i).2.2.1
  let p := fun i => Classical.choose (hex i)
  have hp : ∀ i, p i < (𝔾).states.size ∧ (𝔾).Rep (π i) (p i) :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨p, fun i => ⟨(hp i).1, ?_⟩, fun i => ⟨(hp i).2, (hp i).1⟩⟩
  exact (trans_iff hwf (hp i).1 (hp (i + 1)).1 (hp i).2 (hp (i + 1)).2).mp
    (hπ i).2.2.2.2

theorem model_path (j : State) {p : Nat → Nat} (hp : (𝔾).GPath p) :
    M.Path fun i => (𝔾).lift j (p i) :=
  fun i => lift_trans hdl hdd hwf j j (hp i).1 (hp i).2

/-- Paths of the graph from a state in `cls k` are paths of the model from a
state that agrees with `s` on the `VAR`s -/
theorem path_iff {s : State} {k : Nat} (hk : k < (𝔾).states.size) (hs : (𝔾).Rep s k)
    (P : (Nat → Nat) → Prop) (Q : (Nat → State) → Prop)
    (hPQ : ∀ p π, (𝔾).GPath p → M.Path π → (∀ i, (𝔾).Rep (π i) (p i)) → (P p ↔ Q π)) :
    (∃ p, (𝔾).GPath p ∧ p 0 ∈ ((𝔾).cls[k]!).toList ∧ P p) ↔
      (∃ π, M.Path π ∧ M.Same (π 0) s ∧ Q π) := by
  constructor
  · rintro ⟨p, hp, h0, hP⟩
    have hπ := model_path hdl hdd hwf s hp
    exact ⟨_, hπ, cls_same hdl hdd hwf hk hs h0,
      (hPQ p _ hp hπ fun i => lift_rep _ s (p i)).mp hP⟩
  · rintro ⟨π, hπ, hsame, hQ⟩
    obtain ⟨p, hp, hrep⟩ := graph_path hdl hdd hwf hπ
    exact ⟨p, hp, same_mem_cls hdl hdd hwf hk (hrep 0).2 hs (hrep 0).1 hsame,
      (hPQ p π hp hπ fun i => (hrep i).1).mpr hQ⟩

end

/-- every atom of the formula reads only the variables `N` -/
def CTL.Scoped (N : List String) : CTL → Prop
  | .atom e => e.scoped N = true
  | .not φ => φ.Scoped N
  | .and φ ψ | .or φ ψ | .EU φ ψ | .EBU _ _ φ ψ => φ.Scoped N ∧ ψ.Scoped N
  | .EX φ | .EG φ | .EBF _ _ φ | .EBG _ _ φ => φ.Scoped N

section
variable {M : Model} {ds : List (List Value)} {limit : Nat}
  (hdl : ds.length = M.vars.length)
  (hdd : ∀ i (h1 : i < M.vars.length) (h2 : i < ds.length),
    M.vars[i].2.domain limit = some ds[i])
  (hwf : M.WellFormed)
local notation "𝔾" => graphOf M ds

include hdl hdd hwf

/-- The graph semantics is the model's -/
theorem gsat_iff : ∀ (φ : CTL), φ.Scoped M.names → ∀ (s : State) (k : Nat),
    k < (𝔾).states.size → (𝔾).Rep s k → (GSat (𝔾) φ k ↔ CTL.Sat M φ s) := by
  intro φ
  induction φ with
  | atom e =>
    intro hsc s k hk hs
    simp only [GSat, CTL.Sat, Graph.atomAt, Holds]
    have hag : Env.Agree M.names (Env.at1 ((𝔾).stateOf k)) (Env.at1 s) := by
      intro x hx
      have hxN : x ∈ (𝔾).names.toList := by rw [graphOf_names_toList]; exact hx
      exact ⟨(hs x hxN).symm, rfl⟩
    rw [holds_congr hag hsc]
  | not φ ih =>
    intro hsc s k hk hs; simp only [GSat, CTL.Sat, ih hsc s k hk hs]
  | and φ ψ ih₁ ih₂ =>
    intro hsc s k hk hs; simp only [GSat, CTL.Sat, ih₁ hsc.1 s k hk hs, ih₂ hsc.2 s k hk hs]
  | or φ ψ ih₁ ih₂ =>
    intro hsc s k hk hs; simp only [GSat, CTL.Sat, ih₁ hsc.1 s k hk hs, ih₂ hsc.2 s k hk hs]
  | EX φ ih =>
    intro hsc s k hk hs
    exact path_iff hdl hdd hwf hk hs _ _ fun p π hp _ hr =>
      ih hsc _ _ (hp 1).1 (hr 1)
  | EU φ ψ ih₁ ih₂ =>
    intro hsc s k hk hs
    refine path_iff hdl hdd hwf hk hs _ _ fun p π hp _ hr => ?_
    simp only [ih₁ hsc.1 _ _ (hp _).1 (hr _), ih₂ hsc.2 _ _ (hp _).1 (hr _)]
  | EG φ ih =>
    intro hsc s k hk hs
    refine path_iff hdl hdd hwf hk hs _ _ fun p π hp _ hr => ?_
    simp only [ih hsc _ _ (hp _).1 (hr _)]
  | EBF lo hi φ ih =>
    intro hsc s k hk hs
    refine path_iff hdl hdd hwf hk hs _ _ fun p π hp _ hr => ?_
    simp only [ih hsc _ _ (hp _).1 (hr _)]
  | EBG lo hi φ ih =>
    intro hsc s k hk hs
    refine path_iff hdl hdd hwf hk hs _ _ fun p π hp _ hr => ?_
    simp only [ih hsc _ _ (hp _).1 (hr _)]
  | EBU lo hi φ ψ ih₁ ih₂ =>
    intro hsc s k hk hs
    refine path_iff hdl hdd hwf hk hs _ _ fun p π hp _ hr => ?_
    simp only [ih₁ hsc.1 _ _ (hp _).1 (hr _), ih₂ hsc.2 _ _ (hp _).1 (hr _)]

end

end Smv
