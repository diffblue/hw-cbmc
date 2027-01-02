/-
Module: memoising implementations of `eval`, `usesNext` and `hasOp`

Implementation.  A typed expression embeds the body of every define it
uses (`TExpr.define`), so a chain of defines that each use the previous one
twice, `d1 := d0 & d0; d2 := d1 & d1; ...`, is a tree of exponential size.
The type checker shares the body of a define among its uses, so in memory
it is a DAG of linear size; but `eval`, `usesNext` and `hasOp`
(`Spec/Eval.lean`, `Spec/Core.lean`) walk it as a tree.

The functions here compute the same results with a cache, indexed by the
name of the define and its `next` flag.  A cached result is used only if
the body in the cache equals the body at hand: `sameBody` compares the
pointers first, and the bodies only if the pointers differ.  The `@[csimp]`
theorems at the end make the compiler use these functions in place of the
specification, which stays as it is.
-/

import SmvFrontend.Spec.Eval
import Std.Data.HashMap.Lemmas

namespace Smv

/-! ## Equality -/

-- The derived `BEq` of a nested inductive type is not known to be lawful.
mutual
def Value.eqb : Value → Value → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .enum a, .enum b => a == b
  | .word s w b, .word s' w' b' => s == s' && w == w' && b == b'
  | .array lo vs, .array lo' vs' => lo == lo' && Value.eqbList vs vs'
  | _, _ => false
def Value.eqbList : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => Value.eqb a b && Value.eqbList as bs
  | _, _ => false
end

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

namespace TExpr

mutual
def eqb : TExpr → TExpr → Bool
  | .const v t, .const v' t' => Value.eqb v v' && decide (t = t')
  | .var x n t, .var x' n' t' => x == x' && n == n' && decide (t = t')
  | .define x n b, .define x' n' b' => x == x' && n == n' && eqb b b'
  | .app op as t, .app op' as' t' =>
    decide (op = op') && eqbList as as' && decide (t = t')
  | .typecast e t, .typecast e' t' => eqb e e' && decide (t = t')
  | .cases cs t, .cases cs' t' => eqbCases cs cs' && decide (t = t')
  | _, _ => false
def eqbList : List TExpr → List TExpr → Bool
  | [], [] => true
  | a :: as, b :: bs => eqb a b && eqbList as bs
  | _, _ => false
def eqbCases : List (TExpr × TExpr) → List (TExpr × TExpr) → Bool
  | [], [] => true
  | (c, v) :: cs, (c', v') :: cs' => eqb c c' && eqb v v' && eqbCases cs cs'
  | _, _ => false
end

mutual
theorem eqb_refl : ∀ a : TExpr, eqb a a = true
  | .const v t => by simp [eqb, (Value.eqb_iff v v).2 rfl]
  | .var .. => by simp [eqb]
  | .define _ _ b => by simp [eqb, eqb_refl b]
  | .app _ as _ => by simp [eqb, eqbList_refl as]
  | .typecast e _ => by simp [eqb, eqb_refl e]
  | .cases cs _ => by simp [eqb, eqbCases_refl cs]
theorem eqbList_refl : ∀ as : List TExpr, eqbList as as = true
  | [] => by simp [eqbList]
  | a :: as => by simp [eqbList, eqb_refl a, eqbList_refl as]
theorem eqbCases_refl : ∀ cs : List (TExpr × TExpr), eqbCases cs cs = true
  | [] => by simp [eqbCases]
  | (c, v) :: cs => by simp [eqbCases, eqb_refl c, eqb_refl v, eqbCases_refl cs]
end

mutual
theorem eqb_sound : ∀ a b : TExpr, eqb a b = true → a = b
  | .const v t, b, h => by
    cases b <;> simp [eqb] at h
    obtain ⟨h1, h2⟩ := h
    rw [(Value.eqb_iff _ _).1 h1, h2]
  | .var .., b, h => by
    cases b <;> simp [eqb] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, h2, h3]
  | .define _ _ b₁, b, h => by
    cases b <;> simp [eqb] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, h2, eqb_sound b₁ _ h3]
  | .app _ as _, b, h => by
    cases b <;> simp [eqb] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, eqbList_sound as _ h2, h3]
  | .typecast e _, b, h => by
    cases b <;> simp [eqb] at h
    obtain ⟨h1, h2⟩ := h
    rw [eqb_sound e _ h1, h2]
  | .cases cs _, b, h => by
    cases b <;> simp [eqb] at h
    obtain ⟨h1, h2⟩ := h
    rw [eqbCases_sound cs _ h1, h2]
theorem eqbList_sound : ∀ as bs : List TExpr, eqbList as bs = true → as = bs
  | [], bs, h => by cases bs <;> simp_all [eqbList]
  | a :: as, bs, h => by
    cases bs with
    | nil => simp [eqbList] at h
    | cons b bs =>
      simp only [eqbList, Bool.and_eq_true] at h
      rw [eqb_sound a b h.1, eqbList_sound as bs h.2]
theorem eqbCases_sound :
    ∀ cs cs' : List (TExpr × TExpr), eqbCases cs cs' = true → cs = cs'
  | [], cs', h => by cases cs' <;> simp_all [eqbCases]
  | (c, v) :: cs, cs', h => by
    cases cs' with
    | nil => simp [eqbCases] at h
    | cons p cs' =>
      obtain ⟨c', v'⟩ := p
      simp only [eqbCases, Bool.and_eq_true] at h
      rw [eqb_sound c c' h.1.1, eqb_sound v v' h.1.2, eqbCases_sound cs cs' h.2]
end

/-- `a = b`, decided by comparing the pointers first -/
def sameBody (a b : TExpr) : Bool :=
  withPtrEq a b (fun _ => eqb a b) (fun h => h ▸ eqb_refl a)

theorem sameBody_sound {a b : TExpr} (h : sameBody a b = true) : a = b :=
  eqb_sound a b (by simpa [sameBody, withPtrEq] using h)

end TExpr

/-! ## `eval` -/

/-- the value of the body of a define, indexed by its name and `next` flag -/
abbrev EvalCache := Std.HashMap (String × Bool) (TExpr × Option Value)

/-- every value in the cache is the value of its body -/
def EvalCache.Good (ρ : Env) (m : EvalCache) : Prop :=
  ∀ (k : String × Bool) b v, m[k]? = some (b, v) → eval ρ b = v

theorem EvalCache.Good.insert {ρ : Env} {m : EvalCache} (hm : EvalCache.Good ρ m)
    (k : String × Bool) (b : TExpr) : EvalCache.Good ρ (m.insert k (b, eval ρ b)) := by
  intro k' b' v' h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, h.2]
  · exact hm k' b' v' h

mutual
def evalM (ρ : Env) (m : EvalCache) : TExpr → Option Value × EvalCache
  | .const v _ => (some v, m)
  | .var x false _ => (ρ.cur x, m)
  | .var x true _ => (ρ.nxt x, m)
  | .define x n b =>
    match m[(x, n)]? with
    | some (b', v) =>
      if b'.sameBody b then (v, m)
      else
        let r := evalM ρ m b
        (r.1, r.2.insert (x, n) (b, r.1))
    | none =>
      let r := evalM ρ m b
      (r.1, r.2.insert (x, n) (b, r.1))
  | .typecast e t =>
    let r := evalM ρ m e
    (r.1.bind (Eval.cast t), r.2)
  | .app .and args _ => evalAndM ρ m args
  | .app .or args _ => evalOrM ρ m args
  | .app .implies [a, b] _ =>
    let r := evalM ρ m a
    match r.1 with
    | some (.bool false) => (some (.bool true), r.2)
    | some (.bool true) => evalM ρ r.2 b
    | _ => (none, r.2)
  | .app .ite [c, a, b] _ =>
    let r := evalM ρ m c
    match r.1 with
    | some (.bool true) => evalM ρ r.2 a
    | some (.bool false) => evalM ρ r.2 b
    | _ => (none, r.2)
  | .app op args t =>
    let r := evalListM ρ m args
    (r.1.bind (Eval.applyOp op t), r.2)
  | .cases cs _ => evalCasesM ρ m cs

def evalListM (ρ : Env) (m : EvalCache) : List TExpr → Option (List Value) × EvalCache
  | [] => (some [], m)
  | e :: es =>
    let r := evalM ρ m e
    match r.1 with
    | some v =>
      let rs := evalListM ρ r.2 es
      (rs.1.map (v :: ·), rs.2)
    | none => (none, r.2)

def evalAndM (ρ : Env) (m : EvalCache) : List TExpr → Option Value × EvalCache
  | [] => (some (.bool true), m)
  | e :: es =>
    let r := evalM ρ m e
    match r.1 with
    | some (.bool false) => (some (.bool false), r.2)
    | some (.bool true) => evalAndM ρ r.2 es
    | _ => (none, r.2)

def evalOrM (ρ : Env) (m : EvalCache) : List TExpr → Option Value × EvalCache
  | [] => (some (.bool false), m)
  | e :: es =>
    let r := evalM ρ m e
    match r.1 with
    | some (.bool true) => (some (.bool true), r.2)
    | some (.bool false) => evalOrM ρ r.2 es
    | _ => (none, r.2)

def evalCasesM (ρ : Env) (m : EvalCache) : List (TExpr × TExpr) → Option Value × EvalCache
  | [] => (none, m)
  | (c, v) :: cs =>
    let r := evalM ρ m c
    match r.1 with
    | some (.bool true) => evalM ρ r.2 v
    | some (.bool false) => evalCasesM ρ r.2 cs
    | _ => (none, r.2)
end

/-- `eval` with a cache for the bodies of the defines -/
def evalFast (ρ : Env) (e : TExpr) : Option Value := (evalM ρ {} e).1


/-- The value of a `match` on the result of a sub-evaluation, as `evalM` and
`eval` have it: the same on both sides, given that the sub-evaluation is
correct. -/
theorem evalM_insert {ρ : Env} {m : EvalCache} {b : TExpr}
    (ih : (evalM ρ m b).1 = eval ρ b ∧ EvalCache.Good ρ (evalM ρ m b).2) (k : String × Bool) :
    EvalCache.Good ρ ((evalM ρ m b).2.insert k (b, (evalM ρ m b).1)) := by
  rw [ih.1]; exact ih.2.insert k b

mutual
theorem evalM_spec (ρ : Env) : ∀ (m : EvalCache) (e : TExpr), EvalCache.Good ρ m →
    (evalM ρ m e).1 = eval ρ e ∧ EvalCache.Good ρ (evalM ρ m e).2
  | m, .const .., hm => by simp [evalM, eval, hm]
  | m, .var _ false _, hm => by simp [evalM, eval, hm]
  | m, .var _ true _, hm => by simp [evalM, eval, hm]
  | m, .define x n b, hm => by
    have ih := evalM_spec ρ m b hm
    simp only [evalM, eval]
    split
    · rename_i b' v hlook
      split
      · rename_i hs
        cases TExpr.sameBody_sound hs
        exact ⟨(hm _ _ _ hlook).symm, hm⟩
      · exact ⟨ih.1, evalM_insert ih _⟩
    · exact ⟨ih.1, evalM_insert ih _⟩
  | m, .typecast e t, hm => by
    have ih := evalM_spec ρ m e hm
    simp only [evalM, eval]
    refine ⟨?_, ih.2⟩
    rw [ih.1]; rfl
  | m, .cases cs t, hm => by
    simp only [evalM, eval]; exact evalCasesM_spec ρ m cs hm
  | m, .app op args t, hm => by
    have hl := evalListM_spec ρ m args hm
    cases op
    case and => simp only [evalM, eval]; exact evalAndM_spec ρ m args hm
    case or => simp only [evalM, eval]; exact evalOrM_spec ρ m args hm
    case implies =>
      match args, hl with
      | [a, b], _ =>
        have ha := evalM_spec ρ m a hm
        simp only [evalM, eval]
        rw [← ha.1]
        obtain ⟨h1, h2⟩ := ha
        revert h2
        generalize evalM ρ m a = r
        obtain ⟨v, m'⟩ := r
        intro h2
        rcases v with _ | ⟨_ | _ | _ | _ | _⟩
        all_goals try (simp; exact h2)
        rename_i bb
        cases bb
        · simp; exact h2
        · simpa using evalM_spec ρ m' b h2
      | [], hl | [_], hl | _ :: _ :: _ :: _, hl =>
        simp only [evalM, eval]; exact ⟨by rw [hl.1]; rfl, hl.2⟩
    case ite =>
      match args, hl with
      | [c, a, b], _ =>
        have hc := evalM_spec ρ m c hm
        simp only [evalM, eval]
        rw [← hc.1]
        obtain ⟨h1, h2⟩ := hc
        revert h2
        generalize evalM ρ m c = r
        obtain ⟨v, m'⟩ := r
        intro h2
        rcases v with _ | ⟨_ | _ | _ | _ | _⟩
        all_goals try (simp; exact h2)
        rename_i bb
        cases bb
        · simpa using evalM_spec ρ m' b h2
        · simpa using evalM_spec ρ m' a h2
      | [], hl | [_], hl | [_, _], hl | _ :: _ :: _ :: _ :: _, hl =>
        simp only [evalM, eval]; exact ⟨by rw [hl.1]; rfl, hl.2⟩
    all_goals (simp only [evalM, eval]; exact ⟨by rw [hl.1]; rfl, hl.2⟩)
theorem evalListM_spec (ρ : Env) : ∀ (m : EvalCache) (es : List TExpr), EvalCache.Good ρ m →
    (evalListM ρ m es).1 = evalList ρ es ∧ EvalCache.Good ρ (evalListM ρ m es).2
  | m, [], hm => by simp [evalListM, evalList, hm]
  | m, e :: es, hm => by
    have he := evalM_spec ρ m e hm
    simp only [evalListM, evalList]
    rw [← he.1]
    obtain ⟨h1, h2⟩ := he
    revert h2
    generalize evalM ρ m e = r
    obtain ⟨v, m'⟩ := r
    intro h2
    rcases v with _ | v
    · simp; exact h2
    · have hs := evalListM_spec ρ m' es h2
      simp only
      rw [← hs.1]
      refine ⟨?_, hs.2⟩
      cases (evalListM ρ m' es).1 <;> rfl
theorem evalAndM_spec (ρ : Env) : ∀ (m : EvalCache) (es : List TExpr), EvalCache.Good ρ m →
    (evalAndM ρ m es).1 = evalAnd ρ es ∧ EvalCache.Good ρ (evalAndM ρ m es).2
  | m, [], hm => by simp [evalAndM, evalAnd, hm]
  | m, e :: es, hm => by
    have he := evalM_spec ρ m e hm
    simp only [evalAndM, evalAnd]
    rw [← he.1]
    obtain ⟨h1, h2⟩ := he
    revert h2
    generalize evalM ρ m e = r
    obtain ⟨v, m'⟩ := r
    intro h2
    rcases v with _ | ⟨_ | _ | _ | _ | _⟩
    all_goals try (simp; exact h2)
    rename_i bb
    cases bb
    · simp; exact h2
    · simpa using evalAndM_spec ρ m' es h2
theorem evalOrM_spec (ρ : Env) : ∀ (m : EvalCache) (es : List TExpr), EvalCache.Good ρ m →
    (evalOrM ρ m es).1 = evalOr ρ es ∧ EvalCache.Good ρ (evalOrM ρ m es).2
  | m, [], hm => by simp [evalOrM, evalOr, hm]
  | m, e :: es, hm => by
    have he := evalM_spec ρ m e hm
    simp only [evalOrM, evalOr]
    rw [← he.1]
    obtain ⟨h1, h2⟩ := he
    revert h2
    generalize evalM ρ m e = r
    obtain ⟨v, m'⟩ := r
    intro h2
    rcases v with _ | ⟨_ | _ | _ | _ | _⟩
    all_goals try (simp; exact h2)
    rename_i bb
    cases bb
    · simpa using evalOrM_spec ρ m' es h2
    · simp; exact h2
theorem evalCasesM_spec (ρ : Env) :
    ∀ (m : EvalCache) (cs : List (TExpr × TExpr)), EvalCache.Good ρ m →
    (evalCasesM ρ m cs).1 = evalCases ρ cs ∧ EvalCache.Good ρ (evalCasesM ρ m cs).2
  | m, [], hm => by simp [evalCasesM, evalCases, hm]
  | m, (c, v) :: cs, hm => by
    have hc := evalM_spec ρ m c hm
    simp only [evalCasesM, evalCases]
    rw [← hc.1]
    obtain ⟨h1, h2⟩ := hc
    revert h2
    generalize evalM ρ m c = r
    obtain ⟨w, m'⟩ := r
    intro h2
    rcases w with _ | ⟨_ | _ | _ | _ | _⟩
    all_goals try (simp; exact h2)
    rename_i bb
    cases bb
    · simpa using evalCasesM_spec ρ m' cs h2
    · simpa using evalM_spec ρ m' v h2
end

theorem EvalCache.good_empty (ρ : Env) : EvalCache.Good ρ {} := by
  intro k b v h
  simp at h

@[csimp] theorem eval_eq_evalFast : @eval = @evalFast := by
  funext ρ e
  exact (evalM_spec ρ {} e (EvalCache.good_empty ρ)).1.symm


/-! ## `usesNext` and `hasOp` -/

/-- the result of a Boolean function of the body of a define, indexed by its
name and `next` flag -/
abbrev BoolCache := Std.HashMap (String × Bool) (TExpr × Bool)

/-- every result in the cache is `f` of its body -/
def BoolCache.Good (f : TExpr → Bool) (m : BoolCache) : Prop :=
  ∀ (k : String × Bool) b r, m[k]? = some (b, r) → f b = r

theorem BoolCache.Good.insert {f : TExpr → Bool} {m : BoolCache} (hm : BoolCache.Good f m)
    (k : String × Bool) (b : TExpr) : BoolCache.Good f (m.insert k (b, f b)) := by
  intro k' b' r' h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, h.2]
  · exact hm k' b' r' h

theorem BoolCache.good_empty (f : TExpr → Bool) : BoolCache.Good f {} := by
  intro k b r h
  simp at h

/-- the cached result of `f` for the body `b` of the define `k`, or the one
that `compute` yields -/
@[inline] def BoolCache.lookup (m : BoolCache) (k : String × Bool) (b : TExpr)
    (compute : BoolCache → Bool × BoolCache) : Bool × BoolCache :=
  match m[k]? with
  | some (b', r) =>
    if b'.sameBody b then (r, m)
    else
      let r := compute m
      (r.1, r.2.insert k (b, r.1))
  | none =>
    let r := compute m
    (r.1, r.2.insert k (b, r.1))

theorem BoolCache.lookup_spec {f : TExpr → Bool} {m : BoolCache} (hm : BoolCache.Good f m)
    (k : String × Bool) (b : TExpr) (compute : BoolCache → Bool × BoolCache)
    (hc : (compute m).1 = f b ∧ BoolCache.Good f (compute m).2) :
    (m.lookup k b compute).1 = f b ∧ BoolCache.Good f (m.lookup k b compute).2 := by
  have hins : BoolCache.Good f ((compute m).2.insert k (b, (compute m).1)) := by
    rw [hc.1]; exact hc.2.insert k b
  simp only [BoolCache.lookup]
  split
  · rename_i b' r hlook
    split
    · rename_i hs
      cases TExpr.sameBody_sound hs
      exact ⟨(hm _ _ _ hlook).symm, hm⟩
    · exact ⟨hc.1, hins⟩
  · exact ⟨hc.1, hins⟩

mutual
def usesNextM (m : BoolCache) : TExpr → Bool × BoolCache
  | .const .. => (false, m)
  | .var _ n _ => (n, m)
  | .define x n b =>
    let r := m.lookup (x, n) b (usesNextM · b)
    (n || r.1, r.2)
  | .app _ args _ => usesNextListM m args
  | .typecast e _ => usesNextM m e
  | .cases cs _ => usesNextCasesM m cs
def usesNextListM (m : BoolCache) : List TExpr → Bool × BoolCache
  | [] => (false, m)
  | e :: es =>
    let r := usesNextM m e
    if r.1 then (true, r.2) else usesNextListM r.2 es
def usesNextCasesM (m : BoolCache) : List (TExpr × TExpr) → Bool × BoolCache
  | [] => (false, m)
  | (c, v) :: cs =>
    let r := usesNextM m c
    if r.1 then (true, r.2)
    else
      let r := usesNextM r.2 v
      if r.1 then (true, r.2) else usesNextCasesM r.2 cs
end

mutual
theorem usesNextM_spec : ∀ (m : BoolCache) (e : TExpr), BoolCache.Good TExpr.usesNext m →
    (usesNextM m e).1 = e.usesNext ∧ BoolCache.Good TExpr.usesNext (usesNextM m e).2
  | m, .const .., hm => by simp [usesNextM, TExpr.usesNext, hm]
  | m, .var .., hm => by simp [usesNextM, TExpr.usesNext, hm]
  | m, .define x n b, hm => by
    have h := BoolCache.lookup_spec hm (x, n) b (usesNextM · b) (usesNextM_spec m b hm)
    simp only [usesNextM, TExpr.usesNext]
    exact ⟨by rw [h.1], h.2⟩
  | m, .app _ args _, hm => by
    simp only [usesNextM, TExpr.usesNext]; exact usesNextListM_spec m args hm
  | m, .typecast e _, hm => by
    simp only [usesNextM, TExpr.usesNext]; exact usesNextM_spec m e hm
  | m, .cases cs _, hm => by
    simp only [usesNextM, TExpr.usesNext]; exact usesNextCasesM_spec m cs hm
theorem usesNextListM_spec : ∀ (m : BoolCache) (es : List TExpr),
    BoolCache.Good TExpr.usesNext m →
    (usesNextListM m es).1 = TExpr.usesNextList es ∧
      BoolCache.Good TExpr.usesNext (usesNextListM m es).2
  | m, [], hm => by simp [usesNextListM, TExpr.usesNextList, hm]
  | m, e :: es, hm => by
    have he := usesNextM_spec m e hm
    simp only [usesNextListM, TExpr.usesNextList]
    split
    · rename_i h; rw [← he.1, h]; exact ⟨rfl, he.2⟩
    · rename_i h
      have hs := usesNextListM_spec (usesNextM m e).2 es he.2
      rw [← he.1, (Bool.eq_false_iff.mpr h)]; exact ⟨by simpa using hs.1, hs.2⟩
theorem usesNextCasesM_spec : ∀ (m : BoolCache) (cs : List (TExpr × TExpr)),
    BoolCache.Good TExpr.usesNext m →
    (usesNextCasesM m cs).1 = TExpr.usesNextCases cs ∧
      BoolCache.Good TExpr.usesNext (usesNextCasesM m cs).2
  | m, [], hm => by simp [usesNextCasesM, TExpr.usesNextCases, hm]
  | m, (c, v) :: cs, hm => by
    have hc := usesNextM_spec m c hm
    simp only [usesNextCasesM, TExpr.usesNextCases]
    split
    · rename_i h; rw [← hc.1, h]; exact ⟨rfl, hc.2⟩
    · rename_i h
      have hv := usesNextM_spec (usesNextM m c).2 v hc.2
      split
      · rename_i h'; rw [← hc.1, ← hv.1, h']; exact ⟨by simp, hv.2⟩
      · rename_i h'
        have hs := usesNextCasesM_spec (usesNextM (usesNextM m c).2 v).2 cs hv.2
        rw [← hc.1, ← hv.1, (Bool.eq_false_iff.mpr h), (Bool.eq_false_iff.mpr h')]
        exact ⟨by simpa using hs.1, hs.2⟩
end

/-- `usesNext` with a cache for the bodies of the defines -/
def usesNextFast (e : TExpr) : Bool := (usesNextM {} e).1

@[csimp] theorem usesNext_eq_usesNextFast : @TExpr.usesNext = @usesNextFast := by
  funext e
  exact (usesNextM_spec {} e (BoolCache.good_empty _)).1.symm

mutual
def hasOpM (p : Op → Bool) (m : BoolCache) : TExpr → Bool × BoolCache
  | .const .. | .var .. => (false, m)
  | .define x n b => m.lookup (x, n) b (hasOpM p · b)
  | .app op args _ => if p op then (true, m) else hasOpListM p m args
  | .typecast e _ => hasOpM p m e
  | .cases cs _ => hasOpCasesM p m cs
def hasOpListM (p : Op → Bool) (m : BoolCache) : List TExpr → Bool × BoolCache
  | [] => (false, m)
  | e :: es =>
    let r := hasOpM p m e
    if r.1 then (true, r.2) else hasOpListM p r.2 es
def hasOpCasesM (p : Op → Bool) (m : BoolCache) : List (TExpr × TExpr) → Bool × BoolCache
  | [] => (false, m)
  | (c, v) :: cs =>
    let r := hasOpM p m c
    if r.1 then (true, r.2)
    else
      let r := hasOpM p r.2 v
      if r.1 then (true, r.2) else hasOpCasesM p r.2 cs
end

mutual
theorem hasOpM_spec (p : Op → Bool) : ∀ (m : BoolCache) (e : TExpr),
    BoolCache.Good (TExpr.hasOp p) m →
    (hasOpM p m e).1 = e.hasOp p ∧ BoolCache.Good (TExpr.hasOp p) (hasOpM p m e).2
  | m, .const .., hm => by simp [hasOpM, TExpr.hasOp, hm]
  | m, .var .., hm => by simp [hasOpM, TExpr.hasOp, hm]
  | m, .define x n b, hm => by
    simp only [hasOpM, TExpr.hasOp]
    exact BoolCache.lookup_spec hm (x, n) b (hasOpM p · b) (hasOpM_spec p m b hm)
  | m, .app op args _, hm => by
    simp only [hasOpM, TExpr.hasOp]
    split
    · rename_i h; simp [h, hm]
    · rename_i h
      have hs := hasOpListM_spec p m args hm
      rw [(Bool.eq_false_iff.mpr h)]; exact ⟨by simpa using hs.1, hs.2⟩
  | m, .typecast e _, hm => by
    simp only [hasOpM, TExpr.hasOp]; exact hasOpM_spec p m e hm
  | m, .cases cs _, hm => by
    simp only [hasOpM, TExpr.hasOp]; exact hasOpCasesM_spec p m cs hm
theorem hasOpListM_spec (p : Op → Bool) : ∀ (m : BoolCache) (es : List TExpr),
    BoolCache.Good (TExpr.hasOp p) m →
    (hasOpListM p m es).1 = TExpr.hasOpList p es ∧
      BoolCache.Good (TExpr.hasOp p) (hasOpListM p m es).2
  | m, [], hm => by simp [hasOpListM, TExpr.hasOpList, hm]
  | m, e :: es, hm => by
    have he := hasOpM_spec p m e hm
    simp only [hasOpListM, TExpr.hasOpList]
    split
    · rename_i h; rw [← he.1, h]; exact ⟨rfl, he.2⟩
    · rename_i h
      have hs := hasOpListM_spec p (hasOpM p m e).2 es he.2
      rw [← he.1, (Bool.eq_false_iff.mpr h)]; exact ⟨by simpa using hs.1, hs.2⟩
theorem hasOpCasesM_spec (p : Op → Bool) : ∀ (m : BoolCache) (cs : List (TExpr × TExpr)),
    BoolCache.Good (TExpr.hasOp p) m →
    (hasOpCasesM p m cs).1 = TExpr.hasOpCases p cs ∧
      BoolCache.Good (TExpr.hasOp p) (hasOpCasesM p m cs).2
  | m, [], hm => by simp [hasOpCasesM, TExpr.hasOpCases, hm]
  | m, (c, v) :: cs, hm => by
    have hc := hasOpM_spec p m c hm
    simp only [hasOpCasesM, TExpr.hasOpCases]
    split
    · rename_i h; rw [← hc.1, h]; exact ⟨rfl, hc.2⟩
    · rename_i h
      have hv := hasOpM_spec p (hasOpM p m c).2 v hc.2
      split
      · rename_i h'; rw [← hc.1, ← hv.1, h']; exact ⟨by simp, hv.2⟩
      · rename_i h'
        have hs := hasOpCasesM_spec p (hasOpM p (hasOpM p m c).2 v).2 cs hv.2
        rw [← hc.1, ← hv.1, (Bool.eq_false_iff.mpr h), (Bool.eq_false_iff.mpr h')]
        exact ⟨by simpa using hs.1, hs.2⟩
end

/-- `hasOp` with a cache for the bodies of the defines -/
def hasOpFast (p : Op → Bool) (e : TExpr) : Bool := (hasOpM p {} e).1

@[csimp] theorem hasOp_eq_hasOpFast : @TExpr.hasOp = @hasOpFast := by
  funext p e
  exact (hasOpM_spec p {} e (BoolCache.good_empty _)).1.symm


/-- `holds` with `evalFast` -/
def holdsFast (ρ : Env) (e : TExpr) : Bool :=
  match evalFast ρ e with
  | some (.bool true) => true
  | _ => false

-- `holds` is compiled before `eval_eq_evalFast`, so it needs its own.
@[csimp] theorem holds_eq_holdsFast : @holds = @holdsFast := by
  funext ρ e
  unfold holds holdsFast
  rw [← eval_eq_evalFast]
  rcases eval ρ e with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

/-- `isTemporal` with `hasOpFast` -/
def isTemporalFast (e : TExpr) : Bool := hasOpFast (fun o => o.isCTL || o.isLTL) e

-- `isTemporal` is compiled before `hasOp_eq_hasOpFast`, so it needs its own.
@[csimp] theorem isTemporal_eq_isTemporalFast : @TExpr.isTemporal = @isTemporalFast := by
  funext e
  unfold TExpr.isTemporal isTemporalFast
  rw [← hasOp_eq_hasOpFast]

end Smv
