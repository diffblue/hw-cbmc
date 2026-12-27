import TlaFrontend.Impl.Scope

/-!
# Correctness of the scope check

`TlaFrontend.checkScopes` (the model of `tla_check_scopes`) is sound and
complete for the declarative specification `TlaFrontend.Scope.WellScoped`
of `TlaFrontend.Spec.Scope`, and every error it reports is justified by the
specification (`Violation`):

* `checkScopes_ok_iff : checkScopes ms = .ok () ↔ WellScoped ms`
* `checkScopes_error_violation : checkScopes ms = .error e → Violation ms e`
* `wellScoped_iff_no_violation : WellScoped ms ↔ ∀ e, ¬Violation ms e`

The proof goes through the layers of the checker: expressions (`Occ`
against `checkExpr`, by induction on `Occ` for acceptance and on the size of
the node for errors), the usable modules (`Implemented` against `knownAux`,
using that a usable module is not on an import cycle), the exports
(`Exported` against `exportsAux`), the source order of the items (insertion
sort with distinct keys), the EXTENDS modules, and the items of a module.
Acceptance is shown directly (the checker accepts only well-scoped modules),
the converse from the soundness of the errors and the consistency of the
specification (`moduleWellScoped_iff`).
-/

namespace TlaFrontend.Scope

/-! ## Except -/

/-- `Except` bind succeeds iff both parts succeed. -/
theorem bind_ok {α β : Type} {a : Except Error α} {f : α → Except Error β} {v : β} :
    (a >>= f) = .ok v ↔ ∃ x, a = .ok x ∧ f x = .ok v := by
  cases a <;> simp [bind, Except.bind]

/-- `Except` bind fails iff the first part fails, or it succeeds and the second fails. -/
theorem bind_err {α β : Type} {a : Except Error α} {f : α → Except Error β} {e : Error} :
    (a >>= f) = .error e ↔ a = .error e ∨ ∃ x, a = .ok x ∧ f x = .error e := by
  cases a <;> simp [bind, Except.bind]

/-- `Except` bind of `Unit` computations succeeds iff both parts succeed. -/
theorem bind_ok_unit {a : Except Error Unit} {f : Unit → Except Error Unit} :
    (a >>= f) = .ok () ↔ a = .ok () ∧ f () = .ok () := by
  rw [bind_ok]
  constructor
  · rintro ⟨⟨⟩, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(), h1, h2⟩

/-- `Except` bind of `Unit` computations fails iff the first part fails, or it
succeeds and the second fails. -/
theorem bind_err_unit {β : Type} {a : Except Error Unit} {f : Unit → Except Error β}
    {e : Error} : (a >>= f) = .error e ↔ a = .error e ∨ (a = .ok () ∧ f () = .error e) := by
  rw [bind_err]
  constructor
  · rintro (h | ⟨⟨⟩, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(), h1, h2⟩

/-- Right identity of `Except` bind for `Unit`. -/
theorem bind_pure_unit (a : Except Error Unit) : (a >>= fun _ => pure ()) = a := by
  cases a <;> rfl

/-- Left identity of `Except` bind. -/
theorem pure_bind' {α β : Type} (x : α) (f : α → Except Error β) :
    ((pure x : Except Error α) >>= f) = f x := rfl

/-- `throw` fails with the thrown error. -/
theorem throw_err' {α : Type} {e e' : Error} : (throw e : Except Error α) = .error e' ↔ e = e' := by
  simp [throw, throwThe, MonadExceptOf.throw]

/-- `throw` does not succeed. -/
theorem throw_ok' {α : Type} {x : α} {e : Error} : (throw e : Except Error α) = .ok x ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

/-- `pure` succeeds with its value. -/
theorem pure_ok' {α : Type} {x y : α} : (pure x : Except Error α) = .ok y ↔ x = y := by
  simp [pure, Except.pure]

/-- `pure` does not fail. -/
theorem pure_err' {α : Type} {x : α} {e : Error} : (pure x : Except Error α) = .error e ↔ False := by
  simp [pure, Except.pure]

/-- An `Except` computation either succeeds or fails. -/
theorem except_cases {α : Type} (a : Except Error α) : (∃ x, a = .ok x) ∨ ∃ e, a = .error e := by
  cases a with
  | ok x => exact Or.inl ⟨x, rfl⟩
  | error e => exact Or.inr ⟨e, rfl⟩

/-! ## Unfolding the expression checker -/

/-- `checkExprs` on one expression. -/
theorem checkExprs_single (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (x : Node) :
    checkExprs m sf vis bnd [x] = checkExpr m sf vis bnd x := by
  simp only [checkExprs]
  exact bind_pure_unit _

/-- `checkBoundSets` on one bound. -/
theorem checkBoundSets_single (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (b : Node) :
    checkBoundSets m sf vis bnd [b] = checkBoundSet m sf vis bnd b := by
  simp only [checkBoundSets]
  exact bind_pure_unit _

/-- QUANT: the bounding sets of all but the last operand. -/
theorem checkQuantSets_eq (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) : ∀ ops : List Node,
    checkQuantSets m sf vis bnd ops = checkBoundSets m sf vis bnd (splitLast ops).1
  | [] => by simp [checkQuantSets, splitLast, checkBoundSets]
  | [x] => by simp [checkQuantSets, splitLast, checkBoundSets]
  | b :: c :: rest => by
    simp only [checkQuantSets, splitLast, checkBoundSets]
    rw [checkQuantSets_eq m sf vis bnd (c :: rest)]

/-- QUANT: the last operand. -/
theorem checkLast_eq (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) : ∀ ops : List Node,
    checkLast m sf vis bnd ops = checkExprs m sf vis bnd (splitLast ops).2
  | [] => by simp [checkLast, splitLast, checkExprs]
  | [x] => by simp only [checkLast, splitLast, checkExprs_single]
  | b :: c :: rest => by
    simp only [checkLast, splitLast]
    exact checkLast_eq m sf vis bnd (c :: rest)

/-- The sites of one bound. -/
theorem boundsSites_single (b : Node) : boundsSites [b] = boundSites b := by
  simp [boundsSites]

/-- The check of a binder node: its bounding sets, its identifiers, then the
operands in their scope. -/
theorem binder_eq (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (e : Node) (bs body : List Node)
    (h : binderParts e = some (bs, body)) :
    checkExpr m sf vis bnd e = (do
      checkBoundSets m sf vis bnd bs
      checkSites m vis bnd (boundsSites bs)
      checkExprs m sf vis (bnd ++ pairs (boundsSites bs)) body) := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := e
  cases k
  case quant =>
    simp only [binderParts, Node.kind, Node.operands, Option.some.injEq] at h
    have h1 : bs = (splitLast ops).1 := by rw [h]
    have h2 : body = (splitLast ops).2 := by rw [h]
    subst h1 h2
    simp only [checkExpr, checkQuantSets_eq, checkLast_eq]
  all_goals cases ops <;> simp [binderParts, Node.kind, Node.operands] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    first
      | rfl
      | simp only [checkExpr, checkBinder1, checkBinderMap, checkBoundSets_single,
          boundsSites_single, checkExprs_single]

/-- The check of a node that binds nothing: its own names, then its operands. -/
theorem generic_eq (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (e : Node) (h : binderParts e = none)
    (hk : e.kind ≠ .letIn) :
    checkExpr m sf vis bnd e =
      (checkRefs m sf vis bnd e (refs e) >>= fun _ => checkExprs m sf vis bnd e.operands) := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := e
  cases k
  all_goals first
    | rfl
    | exact absurd rfl hk
    | (cases ops <;> simp [binderParts, Node.kind, Node.operands] at h)

/-- The check of LET: the definitions, then the body with their names bound. -/
theorem let_eq (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String))
    (e : Node) (hk : e.kind = .letIn) :
    checkExpr m sf vis bnd e = (do
      checkLetDefs m sf vis bnd e.definitions
      checkExprs m sf vis (bnd ++ pairs (letSites e.definitions)) e.operands) := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := e
  cases k <;> simp [Node.kind] at hk
  rfl

/-- The check of a definition that is not an instance: the bounding sets of a
function, the parameters and bound identifiers, then the body. -/
theorem checkDef_eq (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (d : Definition) (hk : d.kind ≠ .inst) :
    checkDef m sf vis bnd d = (do
      checkBoundSets m sf vis bnd (if d.kind = .function then d.bounds else [])
      checkSites m vis (bnd ++ [(nameSite d).pair]) (paramSites d ++ fnSites d)
      checkExprs m sf vis (bnd ++ pairs (defBodySites d)) d.body) := by
  obtain ⟨k, name, params, bounds, body, isLocal, l, c, im, subs⟩ := d
  cases k
  · simp only [checkDef, Definition.kind, Definition.bounds, Definition.body, reduceCtorEq,
      ite_false, checkBoundSets, pure_bind']
  · simp only [checkDef, Definition.kind, Definition.bounds, Definition.body, ite_true]
  · exact absurd rfl hk

/-- A binder node refers to no name by itself. -/
theorem refs_binder (e : Node) (bs body : List Node) (h : binderParts e = some (bs, body)) :
    refs e = [] := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := e
  cases k <;> first | rfl | (cases ops <;> simp [binderParts, Node.kind, Node.operands] at h)

/-- A LET node refers to no name by itself. -/
theorem refs_let (e : Node) (hk : e.kind = .letIn) : refs e = [] := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := e
  cases k <;> simp [Node.kind] at hk
  rfl

/-! ## The parts of the expression checker -/

/-- `checkRefs` succeeds iff all names are visible. -/
theorem checkRefs_ok (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (x : Node) :
    ∀ rs, checkRefs m sf vis bnd x rs = .ok () ↔ ∀ r ∈ rs, isVisible vis bnd r.1 = true
  | [] => by simp [checkRefs, pure_ok']
  | r :: rs => by
    simp only [checkRefs]
    split
    · rw [checkRefs_ok m sf vis bnd x rs]; simp_all
    · simp_all [throw_ok']

/-- An error of `checkRefs` is the error for a name that is not visible. -/
theorem checkRefs_err (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (x : Node) (err : Error) :
    ∀ rs, checkRefs m sf vis bnd x rs = .error err →
      ∃ r ∈ rs, isVisible vis bnd r.1 = false ∧ err = unknownError m sf x r
  | [] => by simp [checkRefs, pure_err']
  | r :: rs => by
    simp only [checkRefs]
    split
    · intro h
      obtain ⟨r', hr', h1, h2⟩ := checkRefs_err m sf vis bnd x err rs h
      exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩
    · rename_i hv
      intro h
      rw [throw_err'] at h
      exact ⟨r, List.mem_cons_self, by simpa using hv, h.symm⟩

/-- `checkExprs` succeeds iff each expression is accepted. -/
theorem checkExprs_ok (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) :
    ∀ l, checkExprs m sf vis bnd l = .ok () ↔ ∀ x ∈ l, checkExpr m sf vis bnd x = .ok ()
  | [] => by simp [checkExprs, pure_ok']
  | x :: xs => by
    simp only [checkExprs, bind_ok_unit, checkExprs_ok m sf vis bnd xs, List.mem_cons,
      forall_eq_or_imp]

/-- An error of `checkExprs` is the error of one of the expressions. -/
theorem checkExprs_err (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (err : Error) :
    ∀ l, checkExprs m sf vis bnd l = .error err → ∃ x ∈ l, checkExpr m sf vis bnd x = .error err
  | [] => by simp [checkExprs, pure_err']
  | x :: xs => by
    simp only [checkExprs, bind_err_unit]
    rintro (h | ⟨_, h⟩)
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h'⟩ := checkExprs_err m sf vis bnd err xs h
      exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩

/-- `checkBoundSet` succeeds iff the bounding set is accepted. -/
theorem checkBoundSet_ok (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (b : Node) :
    checkBoundSet m sf vis bnd b = .ok () ↔ ∀ s ∈ boundSet b, checkExpr m sf vis bnd s = .ok () := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := b
  match ops with
  | [] => simp [checkBoundSet, boundSet, Node.operands, pure_ok']
  | [q] => simp [checkBoundSet, boundSet, Node.operands, pure_ok']
  | q :: s :: rest => simp [checkBoundSet, boundSet, Node.operands]

/-- An error of `checkBoundSet` is an error of the bounding set. -/
theorem checkBoundSet_err (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (b : Node) (err : Error) :
    checkBoundSet m sf vis bnd b = .error err →
      ∃ s ∈ boundSet b, checkExpr m sf vis bnd s = .error err := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := b
  match ops with
  | [] => simp [checkBoundSet, boundSet, Node.operands, pure_err']
  | [q] => simp [checkBoundSet, boundSet, Node.operands, pure_err']
  | q :: s :: rest => simp [checkBoundSet, boundSet, Node.operands]

/-- `checkBoundSets` succeeds iff every bounding set is accepted. -/
theorem checkBoundSets_ok (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) : ∀ bs, checkBoundSets m sf vis bnd bs = .ok () →
      ∀ b ∈ bs, ∀ s ∈ boundSet b, checkExpr m sf vis bnd s = .ok ()
  | [] => by simp
  | b :: bs => by
    simp only [checkBoundSets, bind_ok_unit, List.mem_cons, forall_eq_or_imp]
    rintro ⟨h1, h2⟩
    exact ⟨(checkBoundSet_ok m sf vis bnd b).1 h1, checkBoundSets_ok m sf vis bnd bs h2⟩

/-- An error of `checkBoundSets` is an error of a bounding set. -/
theorem checkBoundSets_err (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (err : Error) : ∀ bs,
    checkBoundSets m sf vis bnd bs = .error err →
      ∃ b ∈ bs, ∃ s ∈ boundSet b, checkExpr m sf vis bnd s = .error err
  | [] => by simp [checkBoundSets, pure_err']
  | b :: bs => by
    simp only [checkBoundSets, bind_err_unit]
    rintro (h | ⟨_, h⟩)
    · obtain ⟨s, hs, h⟩ := checkBoundSet_err m sf vis bnd b err h
      exact ⟨b, List.mem_cons_self, s, hs, h⟩
    · obtain ⟨b', hb', s, hs, h⟩ := checkBoundSets_err m sf vis bnd err bs h
      exact ⟨b', List.mem_cons_of_mem _ hb', s, hs, h⟩

/-- The entries of `bound` of a concatenation of sites. -/
theorem pairs_append (a b : List Site) : pairs (a ++ b) = pairs a ++ pairs b := by
  simp [pairs]

/-- The entries of `bound` of one site. -/
theorem pairs_cons (s : Site) (l : List Site) : pairs (s :: l) = s.pair :: pairs l := by
  simp [pairs]

/-- `checkSites` succeeds iff no site has a binding, given the earlier ones. -/
theorem checkSites_ok (m : Module) (vis : Syms) : ∀ (ss : List Site) (bnd : List (String × String)),
    checkSites m vis bnd ss = .ok () →
      ∀ pre s post, ss = pre ++ s :: post → conflictDesc m vis (bnd ++ pairs pre) s.name = none
  | [], _ => by intro _ pre s post h; simp at h
  | s :: ss, bnd => by
    simp only [checkSites]
    split
    · simp [throw_ok']
    · rename_i hc
      intro h pre s0 post hs
      rw [List.cons_eq_append_iff] at hs
      rcases hs with ⟨rfl, hs⟩ | ⟨pre', rfl, hs⟩
      · simp at hs; obtain ⟨rfl, rfl⟩ := hs; simpa [pairs] using hc
      · have := checkSites_ok m vis ss _ h pre' s0 post hs
        simpa [pairs, List.append_assoc] using this

/-- An error of `checkSites` is a site with a binding, given the earlier ones. -/
theorem checkSites_err (m : Module) (vis : Syms) (err : Error) :
    ∀ (ss : List Site) (bnd : List (String × String)), checkSites m vis bnd ss = .error err →
      ∃ pre s post d, ss = pre ++ s :: post ∧
        conflictDesc m vis (bnd ++ pairs pre) s.name = some d ∧ err = shadowError m s d
  | [], _ => by simp [checkSites, pure_err']
  | s :: ss, bnd => by
    simp only [checkSites]
    split
    · rename_i d hc
      intro h
      rw [throw_err'] at h
      exact ⟨[], s, ss, d, rfl, by simpa [pairs] using hc, h.symm⟩
    · intro h
      obtain ⟨pre, s0, post, d, h1, h2, h3⟩ := checkSites_err m vis err ss _ h
      exact ⟨s :: pre, s0, post, d, by simp [h1], by simpa [pairs, List.append_assoc] using h2, h3⟩

/-- `checkSites` on a list with a first element. -/
theorem checkSites_cons (m : Module) (vis : Syms) (bnd : List (String × String)) (s : Site)
    (ss : List Site) :
    checkSites m vis bnd (s :: ss) =
      (checkSites m vis bnd [s] >>= fun _ => checkSites m vis (bnd ++ [s.pair]) ss) := by
  simp only [checkSites]
  split
  · rfl
  · rfl

/-- What an accepted LET list accepts: each definition, with the earlier
names bound, and the names. -/
theorem checkLetDefs_ok (m : Module) (sf : Option String) (vis : Syms) :
    ∀ (defs : List Definition) (bnd : List (String × String)),
      checkLetDefs m sf vis bnd defs = .ok () →
      (∀ pre d post, defs = pre ++ d :: post →
        checkDef m sf vis (bnd ++ pairs (letSites pre)) d = .ok ()) ∧
      checkSites m vis bnd (letSites defs) = .ok ()
  | [], bnd => by
    intro _
    refine ⟨fun pre d post h => by simp at h, ?_⟩
    simp [letSites, checkSites, pure_ok']
  | d :: ds, bnd => by
    simp only [checkLetDefs, bind_ok_unit]
    rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := checkLetDefs_ok m sf vis ds _ h3
    refine ⟨?_, ?_⟩
    · intro pre d0 post h
      rw [List.cons_eq_append_iff] at h
      rcases h with ⟨rfl, h⟩ | ⟨pre', rfl, h⟩
      · simp at h; obtain ⟨rfl, rfl⟩ := h; simpa [letSites, pairs] using h1
      · have := h4 pre' d0 post h
        simpa [letSites, pairs, List.append_assoc] using this
    · simp only [letSites, List.map_cons]
      rw [checkSites_cons, bind_ok_unit]
      exact ⟨h2, by simpa [letSites] using h5⟩

/-- An error of an LET list is an error of a definition, with the earlier
names bound, or of the names. -/
theorem checkLetDefs_err (m : Module) (sf : Option String) (vis : Syms) (err : Error) :
    ∀ (defs : List Definition) (bnd : List (String × String)),
      checkLetDefs m sf vis bnd defs = .error err →
      (∃ pre d post, defs = pre ++ d :: post ∧
        checkDef m sf vis (bnd ++ pairs (letSites pre)) d = .error err) ∨
      checkSites m vis bnd (letSites defs) = .error err
  | [], bnd => by simp [checkLetDefs, pure_err']
  | d :: ds, bnd => by
    simp only [checkLetDefs, bind_err_unit]
    rintro (h | ⟨_, h | ⟨h2, h⟩⟩)
    · exact Or.inl ⟨[], d, ds, rfl, by simpa [letSites, pairs] using h⟩
    · right
      simp only [letSites, List.map_cons]
      rw [checkSites_cons, bind_err_unit]
      exact Or.inl h
    · rcases checkLetDefs_err m sf vis err ds _ h with ⟨pre, d0, post, h3, h4⟩ | h3
      · exact Or.inl ⟨d :: pre, d0, post, by simp [h3],
          by simpa [letSites, pairs, List.append_assoc] using h4⟩
      · right
        simp only [letSites, List.map_cons]
        rw [checkSites_cons, bind_err_unit]
        exact Or.inr ⟨h2, by simpa [letSites] using h3⟩

/-! ## Contexts -/

/-- The context of the checker: core names, `vis` and `bnd`. -/
def ctxOf (m : Module) (vis : Syms) (bnd : List (String × String)) : Ctx :=
  fun n d => (isCoreName n = true ∧ d = builtinDesc) ∨ (∃ s, (n, s) ∈ vis ∧ d = symDesc m s) ∨
    (n, d) ∈ bnd

/-- Binding more sites extends the context. -/
theorem ctxOf_append (m : Module) (vis : Syms) (bnd : List (String × String)) (ss : List Site) :
    ctxOf m vis (bnd ++ pairs ss) = (ctxOf m vis bnd).ext ss := by
  funext n d
  simp only [ctxOf, Ctx.ext, pairs, Site.pair, List.mem_append, List.mem_map, Prod.mk.injEq,
    eq_iff_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · obtain ⟨s, hs, h1, h2⟩ := h; exact Or.inr ⟨s, hs, h1, h2⟩
  · rintro ((h | h | h) | ⟨s, hs, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨s, hs, h1, h2⟩))

/-- `isVisible` decides whether the context binds the name. -/
theorem isVisible_iff (m : Module) (vis : Syms) (bnd : List (String × String)) (n : String) :
    isVisible vis bnd n = true ↔ ∃ d, ctxOf m vis bnd n d := by
  simp only [isVisible, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, ctxOf]
  constructor
  · rintro ((h | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨p.2, hp, rfl⟩)⟩
    · exact ⟨p.2, Or.inr (Or.inr hp)⟩
  · rintro ⟨d, ⟨h, _⟩ | ⟨s, hs, _⟩ | h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨_, hs, rfl⟩)
    · exact Or.inr ⟨_, h, rfl⟩

/-- A binding that `conflictDesc` finds is one of the context. -/
theorem conflictDesc_some (m : Module) (vis : Syms) (bnd : List (String × String))
    (n d : String) (h : conflictDesc m vis bnd n = some d) : ctxOf m vis bnd n d := by
  unfold conflictDesc at h
  by_cases hc : isCoreName n = true
  · simp only [hc, ite_true, Option.some.injEq] at h
    exact Or.inl ⟨hc, h.symm⟩
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i p hv
      have h1 := List.find?_some hv
      have hp := List.mem_of_find?_eq_some hv
      simp only [beq_iff_eq] at h1
      simp only [Option.some.injEq] at h
      refine Or.inr (Or.inl ⟨p.2, ?_, h.symm⟩)
      rw [← h1]
      exact hp
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨p, hv, rfl⟩ := h
      have h1 := List.find?_some hv
      have hp := List.mem_of_find?_eq_some hv
      simp only [beq_iff_eq] at h1
      refine Or.inr (Or.inr ?_)
      rw [← h1]
      exact hp

/-- `conflictDesc` finds no binding iff the context binds the name to
nothing. -/
theorem conflictDesc_none (m : Module) (vis : Syms) (bnd : List (String × String))
    (n : String) : conflictDesc m vis bnd n = none ↔ ¬∃ d, ctxOf m vis bnd n d := by
  constructor
  · rintro h ⟨d, hd⟩
    unfold conflictDesc at h
    by_cases hc : isCoreName n = true
    · simp [hc] at h
    · simp only [hc, Bool.false_eq_true, ite_false] at h
      rcases hd with ⟨hc', _⟩ | ⟨s, hs, _⟩ | hb
      · exact hc hc'
      · split at h
        · simp at h
        · rename_i hv
          exact absurd (List.find?_eq_none.1 hv _ hs) (by simp)
      · split at h
        · simp at h
        · cases hf : List.find? (fun x => x.fst == n) bnd with
          | none => exact absurd (List.find?_eq_none.1 hf _ hb) (by simp)
          | some q => simp [hf] at h
  · intro h
    match hcd : conflictDesc m vis bnd n with
    | none => rfl
    | some d => exact absurd ⟨d, conflictDesc_some m vis bnd n d hcd⟩ h

/-! ## Acceptance of expressions -/

/-- What the specification requires at a point. -/
def PointOk (Γ : Ctx) : Point → Prop
  | .ref x => ∀ r ∈ refs x, ∃ d, Γ r.1 d
  | .bind s => ∀ d, ¬Γ s.name d

/-- The specification of a check without errors: every point is fine. -/
def Good (Γ : Ctx) (s : Syn) : Prop :=
  ∀ Γ' p, Occ Γ s Γ' p → PointOk Γ' p

/-- The error at a point that the specification justifies. -/
def PointErr (m : Module) (sf : Option String) (Γ : Ctx) (err : Error) : Point → Prop
  | .ref x => ∃ r ∈ refs x, (¬∃ d, Γ r.1 d) ∧ err = unknownError m sf x r
  | .bind s => ∃ d, Γ s.name d ∧ err = shadowError m s d

/-- The specification of an error: a point with that error. -/
def Bad (m : Module) (sf : Option String) (Γ : Ctx) (s : Syn) (err : Error) : Prop :=
  ∃ Γ' p, Occ Γ s Γ' p ∧ PointErr m sf Γ' err p

/-- The checker accepts a syntactic object. -/
def SynOk (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String)) :
    Syn → Prop
  | .node e => checkExpr m sf vis bnd e = .ok ()
  | .defn d => checkDef m sf vis bnd d = .ok ()
  | .bounds bs => checkBoundSets m sf vis bnd bs = .ok () ∧
      checkSites m vis bnd (boundsSites bs) = .ok ()
  | .sites ss => checkSites m vis bnd ss = .ok ()

/-- An accepted node refers only to visible names. -/
theorem checkExpr_ok_refs (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (e : Node) (h : checkExpr m sf vis bnd e = .ok ()) :
    ∀ r ∈ refs e, isVisible vis bnd r.1 = true := by
  match hb : binderParts e with
  | some (bs, body) => simp [refs_binder e bs body hb]
  | none =>
    by_cases hk : e.kind = .letIn
    · simp [refs_let e hk]
    · rw [generic_eq m sf vis bnd e hb hk, bind_ok_unit] at h
      exact (checkRefs_ok m sf vis bnd e _).1 h.1

/-- Acceptance for expressions: if the checker accepts, every point is fine. -/
theorem occ_good (m : Module) (sf : Option String) {Γ : Ctx} {s : Syn} {Γ' : Ctx} {p : Point}
    (h : Occ Γ s Γ' p) :
    ∀ vis bnd, Γ = ctxOf m vis bnd → SynOk m sf vis bnd s → PointOk Γ' p := by
  induction h with
  | self =>
    intro vis bnd hΓ hs r hr
    subst hΓ
    exact (isVisible_iff m _ _ _).1 (checkExpr_ok_refs m sf vis bnd _ hs r hr)
  | operand hb hk ho _ ih =>
    intro vis bnd hΓ hs
    simp only [SynOk] at hs
    rw [generic_eq m sf vis bnd _ hb hk, bind_ok_unit] at hs
    exact ih vis bnd hΓ ((checkExprs_ok m sf vis bnd _).1 hs.2 _ ho)
  | binderBounds hb _ ih =>
    intro vis bnd hΓ hs
    simp only [SynOk] at hs
    rw [binder_eq m sf vis bnd _ _ _ hb, bind_ok_unit, bind_ok_unit] at hs
    exact ih vis bnd hΓ ⟨hs.1, hs.2.1⟩
  | binderBody hb ho _ ih =>
    intro vis bnd hΓ hs
    simp only [SynOk] at hs
    rw [binder_eq m sf vis bnd _ _ _ hb, bind_ok_unit, bind_ok_unit] at hs
    exact ih vis _ (by rw [hΓ, ctxOf_append]) ((checkExprs_ok m sf vis _ _).1 hs.2.2 _ ho)
  | boundSet hb hs' _ ih =>
    intro vis bnd hΓ hs
    exact ih vis bnd hΓ (checkBoundSets_ok m sf vis bnd _ hs.1 _ hb _ hs')
  | boundSites _ ih =>
    intro vis bnd hΓ hs
    exact ih vis bnd hΓ hs.2
  | site hss =>
    intro vis bnd hΓ hs d hd
    have := checkSites_ok m vis _ bnd hs _ _ _ hss
    rw [conflictDesc_none, ctxOf_append, ← hΓ] at this
    exact this ⟨d, hd⟩
  | letDef hk hd _ ih =>
    intro vis bnd hΓ hs
    simp only [SynOk] at hs
    rw [let_eq m sf vis bnd _ hk, bind_ok_unit] at hs
    have := (checkLetDefs_ok m sf vis _ _ hs.1).1 _ _ _ hd
    exact ih vis _ (by rw [hΓ, ctxOf_append]) this
  | letSites hk _ ih =>
    intro vis bnd hΓ hs
    simp only [SynOk] at hs
    rw [let_eq m sf vis bnd _ hk, bind_ok_unit] at hs
    exact ih vis bnd hΓ (checkLetDefs_ok m sf vis _ _ hs.1).2
  | letBody hk ho _ ih =>
    intro vis bnd hΓ hs
    simp only [SynOk] at hs
    rw [let_eq m sf vis bnd _ hk, bind_ok_unit] at hs
    exact ih vis _ (by rw [hΓ, ctxOf_append]) ((checkExprs_ok m sf vis _ _).1 hs.2 _ ho)
  | @defSet _ _ d _ _ _ hk hb hs' _ ih =>
    intro vis bnd hΓ hs
    simp only [SynOk] at hs
    rw [checkDef_eq m sf vis bnd d (by rw [hk]; decide), bind_ok_unit, bind_ok_unit] at hs
    simp only [hk, ite_true] at hs
    exact ih vis bnd hΓ (checkBoundSets_ok m sf vis bnd _ hs.1 _ hb _ hs')
  | @defSites _ _ d _ hk _ ih =>
    intro vis bnd hΓ hs
    simp only [SynOk] at hs
    rw [checkDef_eq m sf vis bnd d hk, bind_ok_unit, bind_ok_unit] at hs
    exact ih vis _ (by rw [hΓ, ← ctxOf_append]; rfl) hs.2.1
  | @defBody _ _ d _ _ hk ho _ ih =>
    intro vis bnd hΓ hs
    simp only [SynOk] at hs
    rw [checkDef_eq m sf vis bnd d hk, bind_ok_unit, bind_ok_unit] at hs
    exact ih vis _ (by rw [hΓ, ctxOf_append]) ((checkExprs_ok m sf vis _ _).1 hs.2.2 _ ho)

/-! ## Errors in expressions -/

/-- Strong induction on the size of a node. -/
theorem node_induction (P : Node → Prop)
    (h : ∀ e, (∀ x, sizeOf x < sizeOf e → P x) → P e) : ∀ e, P e := by
  have : ∀ n, ∀ e : Node, sizeOf e < n → P e := by
    intro n
    induction n with
    | zero => intro e he; omega
    | succ n ih => intro e he; exact h e (fun x hx => ih x (by omega))
  exact fun e => this _ e (Nat.lt_succ_self _)

/-- An operand is smaller than its node. -/
theorem sizeOf_operand {x e : Node} (h : x ∈ e.operands) : sizeOf x < sizeOf e := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := e
  have := List.sizeOf_lt_of_mem h
  simp only [Node.operands] at this
  simp only [Node.mk.sizeOf_spec]
  omega

/-- The bounding set is smaller than its bound. -/
theorem sizeOf_boundSet {s b : Node} (h : s ∈ boundSet b) : sizeOf s < sizeOf b := by
  apply sizeOf_operand
  obtain ⟨k, t, ops, l, c, p, defs⟩ := b
  match ops, h with
  | _ :: s' :: _, h => simp [boundSet, Node.operands] at h ⊢; simp [h]

/-- A LET definition is smaller than its node. -/
theorem sizeOf_def {d : Definition} {e : Node} (h : d ∈ e.definitions) :
    sizeOf d < sizeOf e := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := e
  have := List.sizeOf_lt_of_mem h
  simp only [Node.definitions] at this
  simp only [Node.mk.sizeOf_spec]
  omega

/-- The body is smaller than its definition. -/
theorem sizeOf_def_body {o : Node} {d : Definition} (h : o ∈ d.body) : sizeOf o < sizeOf d := by
  obtain ⟨k, name, params, bounds, body, isLocal, l, c, im, subs⟩ := d
  have := List.sizeOf_lt_of_mem h
  simp only [Definition.body] at this
  simp only [Definition.mk.sizeOf_spec]
  omega

/-- A bound is smaller than its function definition. -/
theorem sizeOf_def_bounds {o : Node} {d : Definition} (h : o ∈ d.bounds) :
    sizeOf o < sizeOf d := by
  obtain ⟨k, name, params, bounds, body, isLocal, l, c, im, subs⟩ := d
  have := List.sizeOf_lt_of_mem h
  simp only [Definition.bounds] at this
  simp only [Definition.mk.sizeOf_spec]
  omega

/-- The parts of `splitLast` are elements of the list. -/
theorem mem_splitLast {α : Type} {x : α} : ∀ {l : List α},
    x ∈ (splitLast l).1 ∨ x ∈ (splitLast l).2 → x ∈ l
  | [], h => by simp [splitLast] at h
  | [y], h => by simpa [splitLast] using h
  | y :: z :: rest, h => by
    simp only [splitLast, List.mem_cons] at h
    rcases h with (h | h) | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (mem_splitLast (Or.inl h))
    · exact List.mem_cons_of_mem _ (mem_splitLast (Or.inr h))

/-- The bounds and bodies of a binder are operands. -/
theorem binderParts_mem {e x : Node} {bs body : List Node} (h : binderParts e = some (bs, body))
    (hx : x ∈ bs ∨ x ∈ body) : x ∈ e.operands := by
  obtain ⟨k, t, ops, l, c, p, defs⟩ := e
  simp only [Node.operands]
  cases k
  case quant =>
    simp only [binderParts, Node.kind, Node.operands, Option.some.injEq] at h
    exact mem_splitLast (by rw [h]; exact hx)
  all_goals cases ops <;> simp [binderParts, Node.kind, Node.operands] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals simp at hx ⊢
  all_goals first | exact hx | exact hx.symm

/-- Errors of the checker on `x` are justified. -/
def ErrBad (m : Module) (sf : Option String) (x : Node) : Prop :=
  ∀ vis bnd err, checkExpr m sf vis bnd x = .error err → Bad m sf (ctxOf m vis bnd) (.node x) err

/-- Errors of `checkSites` are justified. -/
theorem sites_bad (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String))
    (ss : List Site) (err : Error) (h : checkSites m vis bnd ss = .error err) :
    Bad m sf (ctxOf m vis bnd) (.sites ss) err := by
  obtain ⟨pre, s, post, d, h1, h2, h3⟩ := checkSites_err m vis err ss bnd h
  have := conflictDesc_some m vis _ _ _ h2
  rw [ctxOf_append] at this
  exact ⟨_, .bind s, Occ.site h1, d, this, h3⟩

/-- Errors in bounding sets are justified, if they are for the sets. -/
theorem boundSets_bad (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) (bs : List Node) (err : Error)
    (ih : ∀ b ∈ bs, ∀ s ∈ boundSet b, ErrBad m sf s)
    (h : checkBoundSets m sf vis bnd bs = .error err) :
    ∃ b ∈ bs, ∃ s ∈ boundSet b, Bad m sf (ctxOf m vis bnd) (.node s) err := by
  obtain ⟨b, hb, s, hs, h⟩ := checkBoundSets_err m sf vis bnd err bs h
  exact ⟨b, hb, s, hs, ih b hb s hs vis bnd err h⟩

/-- Errors in a definition are justified, if they are for its expressions. -/
theorem def_bad (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String))
    (d : Definition) (err : Error)
    (ihb : ∀ b ∈ d.bounds, ∀ s ∈ boundSet b, ErrBad m sf s) (iho : ∀ o ∈ d.body, ErrBad m sf o)
    (h : checkDef m sf vis bnd d = .error err) : Bad m sf (ctxOf m vis bnd) (.defn d) err := by
  by_cases hk : d.kind = .inst
  · obtain ⟨k, name, params, bounds, body, isLocal, l, c, im, subs⟩ := d
    simp only [Definition.kind] at hk
    subst hk
    simp [checkDef, pure_err'] at h
  rw [checkDef_eq m sf vis bnd d hk, bind_err_unit, bind_err_unit] at h
  rcases h with h | ⟨_, h | ⟨_, h⟩⟩
  · by_cases hf : d.kind = .function
    · simp only [hf, ite_true] at h
      obtain ⟨b, hb, s, hs, Γ', p, h1, h2⟩ := boundSets_bad m sf vis bnd _ err ihb h
      exact ⟨Γ', p, Occ.defSet hf hb hs h1, h2⟩
    · simp [hf, checkBoundSets, pure_err'] at h
  · obtain ⟨Γ', p, h1, h2⟩ := sites_bad m sf vis _ _ err h
    rw [show bnd ++ [(nameSite d).pair] = bnd ++ pairs [nameSite d] from rfl, ctxOf_append] at h1
    exact ⟨Γ', p, Occ.defSites hk h1, h2⟩
  · obtain ⟨o, ho, h⟩ := checkExprs_err m sf vis _ err _ h
    obtain ⟨Γ', p, h1, h2⟩ := iho o ho vis _ err h
    rw [ctxOf_append] at h1
    exact ⟨Γ', p, Occ.defBody hk ho h1, h2⟩

/-- Soundness of errors for expressions: every error of `checkExpr` is justified. -/
theorem errBad (m : Module) (sf : Option String) : ∀ e, ErrBad m sf e := by
  apply node_induction
  intro e ih vis bnd err h
  match hb : binderParts e with
  | some (bs, body) =>
    rw [binder_eq m sf vis bnd e bs body hb, bind_err_unit, bind_err_unit] at h
    rcases h with h | ⟨_, h | ⟨_, h⟩⟩
    · obtain ⟨b, hb', s, hs, Γ', p, h1, h2⟩ := boundSets_bad m sf vis bnd bs err
        (fun b hb' s hs => ih s (Nat.lt_trans (sizeOf_boundSet hs)
          (sizeOf_operand (binderParts_mem hb (Or.inl hb'))))) h
      exact ⟨Γ', p, Occ.binderBounds hb (Occ.boundSet hb' hs h1), h2⟩
    · obtain ⟨Γ', p, h1, h2⟩ := sites_bad m sf vis bnd _ err h
      exact ⟨Γ', p, Occ.binderBounds hb (Occ.boundSites h1), h2⟩
    · obtain ⟨o, ho, h⟩ := checkExprs_err m sf vis _ err body h
      obtain ⟨Γ', p, h1, h2⟩ :=
        ih o (sizeOf_operand (binderParts_mem hb (Or.inr ho))) vis _ err h
      rw [ctxOf_append] at h1
      exact ⟨Γ', p, Occ.binderBody hb ho h1, h2⟩
  | none =>
    by_cases hk : e.kind = .letIn
    · rw [let_eq m sf vis bnd e hk, bind_err_unit] at h
      rcases h with h | ⟨_, h⟩
      · rcases checkLetDefs_err m sf vis err _ bnd h with ⟨pre, d, post, hd, h⟩ | h
        · have hdm : d ∈ e.definitions := by simp [hd]
          obtain ⟨Γ', p, h1, h2⟩ := def_bad m sf vis _ d err
            (fun b hb' s hs => ih s (Nat.lt_trans (sizeOf_boundSet hs)
              (Nat.lt_trans (sizeOf_def_bounds hb') (sizeOf_def hdm))))
            (fun o ho => ih o (Nat.lt_trans (sizeOf_def_body ho) (sizeOf_def hdm))) h
          rw [ctxOf_append] at h1
          exact ⟨Γ', p, Occ.letDef hk hd h1, h2⟩
        · obtain ⟨Γ', p, h1, h2⟩ := sites_bad m sf vis bnd _ err h
          exact ⟨Γ', p, Occ.letSites hk h1, h2⟩
      · obtain ⟨o, ho, h⟩ := checkExprs_err m sf vis _ err _ h
        obtain ⟨Γ', p, h1, h2⟩ := ih o (sizeOf_operand ho) vis _ err h
        rw [ctxOf_append] at h1
        exact ⟨Γ', p, Occ.letBody hk ho h1, h2⟩
    · rw [generic_eq m sf vis bnd e hb hk, bind_err_unit] at h
      rcases h with h | ⟨_, h⟩
      · obtain ⟨r, hr, h1, h2⟩ := checkRefs_err m sf vis bnd e err _ h
        refine ⟨_, .ref e, Occ.self, r, hr, ?_, h2⟩
        rw [← isVisible_iff m vis bnd]
        simp [h1]
      · obtain ⟨o, ho, h⟩ := checkExprs_err m sf vis bnd err _ h
        obtain ⟨Γ', p, h1, h2⟩ := ih o (sizeOf_operand ho) vis bnd err h
        exact ⟨Γ', p, Occ.operand hb hk ho h1, h2⟩

/-! ## Usable modules and exports -/

/-- An import edge: the loaded module `x` uses `y`. -/
def Edge (ms : List Module) (x y : String) : Prop :=
  isStdModule x = false ∧ ∃ m, lookup ms x = some m ∧ y ∈ m.imports

/-- Reflexive-transitive closure of `Edge`. -/
inductive Star (ms : List Module) : String → String → Prop where
  /-- No step. -/
  | refl (x : String) : Star ms x x
  /-- One more step at the front. -/
  | step {x y z : String} : Edge ms x y → Star ms y z → Star ms x z

/-- Transitive closure of `Edge`. -/
def Plus (ms : List Module) (x z : String) : Prop :=
  ∃ y, Edge ms x y ∧ Star ms y z

/-- `Star` extended by an edge at the end. -/
theorem star_snoc {ms : List Module} {x y z : String} (h : Star ms x y) (e : Edge ms y z) :
    Star ms x z := by
  induction h with
  | refl => exact .step e (.refl _)
  | step e' _ ih => exact .step e' (ih e)

/-- `Plus` extended by an edge at the end. -/
theorem plus_snoc {ms : List Module} {x y z : String} (h : Plus ms x y) (e : Edge ms y z) :
    Plus ms x z := by
  obtain ⟨w, e1, h1⟩ := h
  exact ⟨w, e1, star_snoc h1 e⟩

/-- A usable module is not on an import cycle (nor is anything it reaches). -/
theorem implemented_acyclic {ms : List Module} {x : String} (h : Implemented ms x) :
    ∀ z, Star ms x z → ¬Plus ms z x := by
  induction h with
  | std hs =>
    intro z hz
    cases hz with
    | refl => rintro ⟨y, ⟨h1, _⟩, _⟩; simp [hs] at h1
    | step e _ => simp [Edge, hs] at e
  | @user M m hs hl _ ih =>
    intro z hz hp
    cases hz with
    | refl =>
      obtain ⟨y, ⟨_, m', hl', hy⟩, hyx⟩ := hp
      rw [hl] at hl'
      cases hl'
      exact ih y hy M hyx ⟨y, ⟨hs, m, hl, hy⟩, .refl _⟩
    | step e hyz =>
      obtain ⟨_, m', hl', hy⟩ := e
      rw [hl] at hl'
      cases hl'
      exact ih _ hy z hyz (plus_snoc hp ⟨hs, m, hl, hy⟩)

/-- Inversion of `Implemented` for a user module. -/
theorem implemented_user {ms : List Module} {M : String} (h : Implemented ms M)
    (hs : isStdModule M = false) :
    ∃ m, lookup ms M = some m ∧ ∀ i ∈ m.imports, Implemented ms i := by
  cases h with
  | std h => simp [h] at hs
  | user _ hl hi => exact ⟨_, hl, hi⟩

/-- `knownList` decides the conjunction. -/
theorem knownList_spec (f : String → Option Bool) (P : String → Prop) :
    ∀ l, (∀ x ∈ l, ∃ b, f x = some b ∧ (b = true ↔ P x)) →
      ∃ b, knownList f l = some b ∧ (b = true ↔ ∀ x ∈ l, P x)
  | [], _ => ⟨true, rfl, by simp⟩
  | x :: xs, h => by
    obtain ⟨b, hb, hP⟩ := h x (by simp)
    obtain ⟨b', hb', hP'⟩ := knownList_spec f P xs (fun y hy => h y (by simp [hy]))
    cases b with
    | true => exact ⟨b', by simp [knownList, hb, hb'], by simp_all⟩
    | false => exact ⟨false, by simp [knownList, hb], by simp_all⟩

/-- `lookup` returns a loaded module of that name. -/
theorem lookup_some {ms : List Module} {x : String} {m : Module} (h : lookup ms x = some m) :
    m ∈ ms ∧ m.name = x := by
  have := List.mem_of_getLast? h
  simp only [List.mem_filter, beq_iff_eq] at this
  exact this

/-- `knownAux` decides `Implemented`, if the fuel exceeds the available names and every loaded module is available or an ancestor of `M`. -/
theorem knownAux_spec (ms : List Module) : ∀ fuel avail M, avail.length < fuel →
    (∀ x, (lookup ms x).isSome → x ∈ avail ∨ Plus ms x M) →
    ∃ b, knownAux ms fuel avail M = some b ∧ (b = true ↔ Implemented ms M)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, avail, M, hlen, hinv => by
    simp only [knownAux]
    by_cases hs : isStdModule M = true
    · exact ⟨true, by simp [hs], by simp [Implemented.std hs]⟩
    · have hs' : isStdModule M = false := by simpa using hs
      simp only [hs', Bool.false_eq_true, ite_false]
      match hl : lookup ms M with
      | none =>
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h
        obtain ⟨m, hm, _⟩ := implemented_user h hs'
        simp [hl] at hm
      | some m =>
        simp only
        by_cases ha : avail.contains M = true
        · simp only [ha, ite_true]
          have hmem : M ∈ avail := by simpa using ha
          have hlen' : (avail.erase M).length < fuel := by
            rw [List.length_erase_of_mem hmem]
            have := List.length_pos_of_mem hmem
            omega
          obtain ⟨b, hb, hP⟩ := knownList_spec _ (Implemented ms) m.imports (fun i hi =>
            knownAux_spec ms fuel (avail.erase M) i hlen' (fun x hx => by
              rcases hinv x hx with h | h
              · by_cases hxM : x = M
                · subst hxM
                  exact Or.inr ⟨i, ⟨hs', m, hl, hi⟩, .refl _⟩
                · exact Or.inl ((List.mem_erase_of_ne hxM).2 h)
              · exact Or.inr (plus_snoc h ⟨hs', m, hl, hi⟩)))
          refine ⟨b, hb, hP.trans ?_⟩
          constructor
          · exact fun h => Implemented.user hs' hl h
          · intro h
            obtain ⟨m', hm', hi⟩ := implemented_user h hs'
            rw [hl] at hm'
            cases hm'
            exact hi
        · simp only [ha, Bool.false_eq_true, ite_false]
          refine ⟨false, rfl, ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          intro h
          have hmem : M ∉ avail := by simpa using ha
          rcases hinv M (by simp [hl]) with h' | h'
          · exact hmem h'
          · exact implemented_acyclic h M (.refl _) h'

/-- `importsKnown` decides `Checked`. -/
theorem importsKnown_spec (ms : List Module) (m : Module) :
    ∃ b, importsKnown ms m = some b ∧ (b = true ↔ Checked ms m) := by
  obtain ⟨b, hb, hP⟩ := knownList_spec _ (Implemented ms) m.imports (fun i _ =>
    knownAux_spec ms (ms.length + 1) (ms.map (·.name)) i (by simp) (fun x hx => by
      obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 hx
      obtain ⟨h1, h2⟩ := lookup_some hm'
      exact Or.inl (List.mem_map.2 ⟨m', h1, h2⟩)))
  exact ⟨b, hb, hP⟩

/-- `collect` computes the union. -/
theorem collect_spec (f : String → Option Syms) (P : String → String → Sym → Prop) :
    ∀ l, (∀ x ∈ l, ∃ r, f x = some r ∧ ∀ n s, (n, s) ∈ r ↔ P x n s) →
      ∃ r, collect f l = some r ∧ ∀ n s, (n, s) ∈ r ↔ ∃ x ∈ l, P x n s
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: xs, h => by
    obtain ⟨r, hr, hP⟩ := h x (by simp)
    obtain ⟨r', hr', hP'⟩ := collect_spec f P xs (fun y hy => h y (by simp [hy]))
    refine ⟨r ++ r', by simp [collect, hr, hr'], fun n s => ?_⟩
    simp [hP, hP']

/-- `dedup` keeps the elements. -/
theorem dedup_mem : ∀ (l : Syms) (x : String × Sym), x ∈ dedup l ↔ x ∈ l
  | [], x => by simp [dedup]
  | y :: ys, x => by
    simp only [dedup, List.mem_cons, List.mem_filter, decide_eq_true_eq, dedup_mem ys x]
    by_cases h : x = y
    · simp [h]
    · simp [h]

/-- The definitions among the symbols. -/
theorem instPart_mem (l : Syms) (n : String) (s : Sym) :
    (n, s) ∈ instPart l ↔ (n, s) ∈ l ∧ s.kind.isDecl = false := by
  simp [instPart]

/-- `ownExports` lists the `OwnExport` symbols. -/
theorem ownExports_iff (m : Module) (n : String) (s : Sym) :
    (n, s) ∈ ownExports m ↔ OwnExport m n s := by
  simp only [ownExports, OwnExport, List.mem_append, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ((((⟨c, hc, h1, h2⟩ | ⟨v, hv, h1, h2⟩) | ⟨d, ⟨hd, hl⟩, h1, h2⟩) |
      ⟨d, ⟨hd, hl⟩, h1, h2⟩) | ⟨a, ⟨ha, hn⟩, h1, h2⟩)
    · exact Or.inl ⟨c, hc, h1, h2.symm⟩
    · exact Or.inr (Or.inl ⟨v, hv, h1, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨d, hd, by simpa using hl, h1, h2.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hd, by simpa using hl, h1, h2.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, by simpa using hn, h1, h2.symm⟩)))
  · rintro (⟨c, hc, h1, h2⟩ | ⟨v, hv, h1, h2⟩ | ⟨d, hd, hl, h1, h2⟩ | ⟨d, hd, hl, h1, h2⟩ |
      ⟨a, ha, hn, h1, h2⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c, hc, h1, h2.symm⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨v, hv, h1, h2.symm⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨d, ⟨hd, by simpa using hl⟩, h1, h2.symm⟩))
    · exact Or.inl (Or.inr ⟨d, ⟨hd, by simpa using hl⟩, h1, h2.symm⟩)
    · exact Or.inr ⟨a, ⟨ha, by simpa using hn⟩, h1, h2.symm⟩

/-- Inversion of `Exported` for a user module. -/
theorem exported_user {ms : List Module} {M n : String} {s : Sym} {m : Module}
    (hs : isStdModule M = false) (hl : lookup ms M = some m) :
    Exported ms M n s ↔ OwnExport m n s ∨ (∃ e ∈ m.extends_, Exported ms e n s) ∨
      (∃ i ∈ m.instances, i.isLocal = false ∧ Exported ms i.module n s ∧
        s.kind.isDecl = false) := by
  constructor
  · intro h
    cases h with
    | std h => simp [h] at hs
    | own _ hl' ho => rw [hl] at hl'; cases hl'; exact Or.inl ho
    | ext _ hl' he hx => rw [hl] at hl'; cases hl'; exact Or.inr (Or.inl ⟨_, he, hx⟩)
    | inst _ hl' hi hloc hx hd =>
      rw [hl] at hl'; cases hl'; exact Or.inr (Or.inr ⟨_, hi, hloc, hx, hd⟩)
  · rintro (h | ⟨e, he, h⟩ | ⟨i, hi, hloc, h, hd⟩)
    · exact .own hs hl h
    · exact .ext hs hl he h
    · exact .inst hs hl hi hloc h hd

/-- `exportsAux` computes `Exported` for a usable module, under the invariant
of `knownAux_spec`. -/
theorem exportsAux_spec (ms : List Module) : ∀ fuel avail M, avail.length < fuel →
    (∀ x, (lookup ms x).isSome → x ∈ avail ∨ Plus ms x M) → Implemented ms M →
    ∃ l, exportsAux ms fuel avail M = some l ∧ ∀ n s, (n, s) ∈ l ↔ Exported ms M n s
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, avail, M, hlen, hinv, himp => by
    simp only [exportsAux]
    by_cases hs : isStdModule M = true
    · refine ⟨(stdExports M).map (fun n => (n, stdSym n)), by simp [hs], fun n s => ?_⟩
      simp only [List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨a, ha, rfl, rfl⟩
        exact .std hs ha
      · intro h
        cases h with
        | std _ h => exact ⟨n, h, rfl, rfl⟩
        | own h => simp [hs] at h
        | ext h => simp [hs] at h
        | inst h => simp [hs] at h
    · have hs' : isStdModule M = false := by simpa using hs
      simp only [hs', Bool.false_eq_true, ite_false]
      obtain ⟨m, hl, himps⟩ := implemented_user himp hs'
      simp only [hl]
      have hmem : M ∈ avail := by
        rcases hinv M (by simp [hl]) with h' | h'
        · exact h'
        · exact absurd h' (implemented_acyclic himp M (.refl _))
      have hlen' : (avail.erase M).length < fuel := by
        rw [List.length_erase_of_mem hmem]
        have := List.length_pos_of_mem hmem
        omega
      have hinv' : ∀ i ∈ m.imports, ∀ x, (lookup ms x).isSome →
          x ∈ avail.erase M ∨ Plus ms x i := fun i hi x hx => by
        rcases hinv x hx with h | h
        · by_cases hxM : x = M
          · subst hxM
            exact Or.inr ⟨i, ⟨hs', m, hl, hi⟩, .refl _⟩
          · exact Or.inl ((List.mem_erase_of_ne hxM).2 h)
        · exact Or.inr (plus_snoc h ⟨hs', m, hl, hi⟩)
      have hrec : ∀ i ∈ m.imports, ∃ l, exportsAux ms fuel (avail.erase M) i = some l ∧
          ∀ n s, (n, s) ∈ l ↔ Exported ms i n s := fun i hi =>
        exportsAux_spec ms fuel (avail.erase M) i hlen' (hinv' i hi) (himps i hi)
      obtain ⟨a, ha, hA⟩ := collect_spec _ (Exported ms) m.extends_ (fun e he =>
        hrec e (by simp [Module.imports, he]))
      obtain ⟨b, hb, hB⟩ := collect_spec _ (Exported ms)
        ((m.instances.filter (!·.isLocal)).map (·.module)) (fun i hi => by
          simp only [List.mem_map, List.mem_filter] at hi
          obtain ⟨ins, ⟨hins, _⟩, rfl⟩ := hi
          have hmi : ins.module ∈ m.imports := by
            simp only [Module.imports, List.mem_append, List.mem_map]
            exact Or.inl (Or.inr ⟨ins, hins, rfl⟩)
          exact hrec _ hmi)
      have hc : avail.contains M = true := by simpa using hmem
      simp only [hc, ite_true, ha, hb]
      refine ⟨_, rfl, fun n s => ?_⟩
      rw [exported_user hs' hl, dedup_mem]
      simp only [List.mem_append, hA, instPart_mem, hB, ownExports_iff, List.mem_map,
        List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ((h | ⟨⟨_, ⟨i, ⟨hi, hloc⟩, rfl⟩, h⟩, hd⟩) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨i, hi, hloc, h, hd⟩)
        · exact Or.inl h
      · rintro (h | h | ⟨i, hi, hloc, h, hd⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨⟨_, ⟨i, ⟨hi, hloc⟩, rfl⟩, h⟩, hd⟩)

/-- `exportsOf` computes `Exported` for a usable module. -/
theorem exportsOf_spec (ms : List Module) (M : String) (h : Implemented ms M) :
    ∃ l, exportsOf ms M = some l ∧ ∀ n s, (n, s) ∈ l ↔ Exported ms M n s := by
  unfold exportsOf
  exact exportsAux_spec ms (ms.length + 1) (ms.map (·.name)) M (by simp) (fun x hx => by
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨h1, h2⟩ := lookup_some hm'
    exact Or.inl (List.mem_map.2 ⟨m', h1, h2⟩)) h

/-! ## Source order -/

/-- Abbreviation for keys. -/
abbrev Key := Nat × Nat × Nat × Nat

/-- `keyLtb` decides `KeyLt`. -/
theorem keyLtb_iff (a b : Key) : keyLtb a b = true ↔ KeyLt a b := by
  simp only [keyLtb, KeyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

/-- `KeyLt` is irreflexive. -/
theorem keyLt_irrefl (a : Key) : ¬KeyLt a a := by
  simp only [KeyLt]; omega

/-- `KeyLt` is transitive. -/
theorem keyLt_trans {a b c : Key} (h1 : KeyLt a b) (h2 : KeyLt b c) : KeyLt a c := by
  simp only [KeyLt] at *; omega

/-- `KeyLt` is asymmetric. -/
theorem keyLt_asymm {a b : Key} (h1 : KeyLt a b) : ¬KeyLt b a :=
  fun h2 => keyLt_irrefl a (keyLt_trans h1 h2)

/-- `KeyLt` is total on distinct keys. -/
theorem keyLt_total {a b : Key} (h : a ≠ b) : KeyLt a b ∨ KeyLt b a := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [KeyLt]
  simp only [ne_eq, Prod.mk.injEq] at h
  omega

/-- The reflexive order `¬KeyLt b a` is transitive. -/
theorem not_keyLt_trans {a b c : Key} (h1 : ¬KeyLt b a) (h2 : ¬KeyLt c b) : ¬KeyLt c a := by
  intro h
  by_cases hab : a = b
  · subst hab; exact h2 h
  · rcases keyLt_total hab with h' | h'
    · exact h2 (keyLt_trans h h')
    · exact h1 h'

/-- Insertion permutes. -/
theorem insertKeyed_perm {α : Type} (x : α × Key) :
    ∀ l, (insertKeyed x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    simp only [insertKeyed]
    split
    · exact ((insertKeyed_perm x ys).cons y).trans (.swap x y ys)
    · exact .refl _

/-- Sorting permutes. -/
theorem sortKeyed_perm {α : Type} : ∀ l : List (α × Key), (sortKeyed l).Perm l
  | [] => .refl _
  | x :: xs => (insertKeyed_perm x _).trans ((sortKeyed_perm xs).cons x)

/-- Insertion keeps a list sorted. -/
theorem insertKeyed_sorted {α : Type} (x : α × Key) :
    ∀ l, l.Pairwise (fun a b => ¬KeyLt b.2 a.2) →
      (insertKeyed x l).Pairwise (fun a b => ¬KeyLt b.2 a.2)
  | [], _ => by simp [insertKeyed]
  | y :: ys, h => by
    rw [List.pairwise_cons] at h
    simp only [insertKeyed]
    split
    · rename_i hyx
      rw [keyLtb_iff] at hyx
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, insertKeyed_sorted x ys h.2⟩
      rcases List.mem_cons.1 ((insertKeyed_perm x ys).mem_iff.1 hz) with rfl | hz
      · exact keyLt_asymm hyx
      · exact h.1 z hz
    · rename_i hyx
      have hyx : ¬KeyLt y.2 x.2 := by rw [← keyLtb_iff]; simpa using hyx
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ⟨h.1, h.2⟩⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hyx
      · exact not_keyLt_trans hyx (h.1 z hz)

/-- Sorting sorts. -/
theorem sortKeyed_sorted {α : Type} :
    ∀ l : List (α × Key), (sortKeyed l).Pairwise (fun a b => ¬KeyLt b.2 a.2)
  | [] => by simp [sortKeyed]
  | x :: xs => insertKeyed_sorted x _ (sortKeyed_sorted xs)

/-- With distinct keys, the sorted list is strictly increasing. -/
theorem sortKeyed_strict {α : Type} (l : List (α × Key)) (h : l.Pairwise (fun a b => a.2 ≠ b.2)) :
    (sortKeyed l).Pairwise (fun a b => KeyLt a.2 b.2) := by
  have h1 := (sortKeyed_perm l).pairwise_iff (R := fun a b => a.2 ≠ b.2)
    (fun h => Ne.symm h) |>.2 h
  refine (h1.and (sortKeyed_sorted l)).imp ?_
  rintro a b ⟨hne, hle⟩
  rcases keyLt_total hne with h | h
  · exact h
  · exact absurd h hle

/-- In a strictly increasing list, the elements before `x` are those with smaller keys. -/
theorem before_iff {α : Type} {L pre post : List (α × Key)} {x y : α × Key}
    (hs : L.Pairwise (fun a b => KeyLt a.2 b.2)) (hL : L = pre ++ x :: post) (hy : y ∈ L) :
    y ∈ pre ↔ KeyLt y.2 x.2 := by
  subst hL
  rw [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨_, ⟨hx, _⟩, hpx⟩ := hs
  constructor
  · intro h; exact hpx y h x (by simp)
  · intro h
    rcases List.mem_append.1 hy with hy | hy
    · exact hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd h (keyLt_irrefl _)
      · exact absurd (hx y hy) (keyLt_asymm h)

/-! ## The items -/

/-- The elements of `indexed`. -/
theorem indexed_mem {α : Type} {x : α} {j : Nat} :
    ∀ (s : Nat) (l : List α), (x, j) ∈ indexed s l ↔ s ≤ j ∧ l[j - s]? = some x
  | s, [] => by simp [indexed]
  | s, y :: ys => by
    simp only [indexed, List.mem_cons, Prod.mk.injEq, indexed_mem (s + 1) ys]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
      · simp
      · refine ⟨by omega, ?_⟩
        have : j - s = (j - (s + 1)) + 1 := by omega
        rw [this]
        simpa using h2
    · rintro ⟨h1, h2⟩
      by_cases hj : j = s
      · subst hj; simp at h2; exact Or.inl ⟨h2.symm, rfl⟩
      · right
        refine ⟨by omega, ?_⟩
        have : j - s = (j - (s + 1)) + 1 := by omega
        rw [this] at h2
        simpa using h2

/-- The indices of `indexed` increase. -/
theorem indexed_pairwise {α : Type} : ∀ (s : Nat) (l : List α),
    (indexed s l).Pairwise (fun a b => a.2 < b.2)
  | s, [] => by simp [indexed]
  | s, y :: ys => by
    simp only [indexed, List.pairwise_cons]
    refine ⟨fun b hb => ?_, indexed_pairwise (s + 1) ys⟩
    obtain ⟨x, j⟩ := b
    have := ((indexed_mem (s + 1) ys).1 hb).1
    simp only
    omega

/-- The elements of a mapped `indexed 0`. -/
theorem mem_indexed_map {α β : Type} (f : α × Nat → β) (l : List α) (p : β) :
    p ∈ (indexed 0 l).map f ↔ ∃ i x, l[i]? = some x ∧ p = f (x, i) := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨x, i⟩, h, rfl⟩
    exact ⟨i, x, by simpa using ((indexed_mem 0 l).1 h).2, rfl⟩
  · rintro ⟨i, x, h, rfl⟩
    exact ⟨(x, i), (indexed_mem 0 l).2 ⟨Nat.zero_le _, by simpa using h⟩, rfl⟩

/-- The elements of `keyedItems` are the items of the module with their keys. -/
theorem keyedItems_mem (m : Module) (p : Item × Key) :
    p ∈ keyedItems m ↔ ∃ k i it, m.itemAt k i = some it ∧ p = (it, it.key k i) := by
  simp only [keyedItems, List.mem_append, mem_indexed_map]
  constructor
  · rintro (((((⟨i, x, h, rfl⟩ | ⟨i, x, h, rfl⟩) | ⟨i, x, h, rfl⟩) | ⟨i, x, h, rfl⟩) |
      ⟨i, x, h, rfl⟩) | ⟨i, x, h, rfl⟩)
    · exact ⟨0, i, _, by simp [Module.itemAt, h], rfl⟩
    · exact ⟨1, i, _, by simp [Module.itemAt, h], rfl⟩
    · exact ⟨2, i, _, by simp [Module.itemAt, h], rfl⟩
    · exact ⟨3, i, _, by simp [Module.itemAt, h], rfl⟩
    · exact ⟨4, i, _, by simp [Module.itemAt, h], rfl⟩
    · exact ⟨5, i, _, by simp [Module.itemAt, h], rfl⟩
  · rintro ⟨k, i, it, h, rfl⟩
    match k, h with
    | 0, h =>
      simp only [Module.itemAt, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, x, hx, rfl⟩))))
    | 1, h =>
      simp only [Module.itemAt, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, x, hx, rfl⟩))))
    | 2, h =>
      simp only [Module.itemAt, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, x, hx, rfl⟩)))
    | 3, h =>
      simp only [Module.itemAt, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact Or.inl (Or.inl (Or.inr ⟨i, x, hx, rfl⟩))
    | 4, h =>
      simp only [Module.itemAt, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact Or.inl (Or.inr ⟨i, x, hx, rfl⟩)
    | 5, h =>
      simp only [Module.itemAt, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact Or.inr ⟨i, x, hx, rfl⟩
    | k + 6, h => simp [Module.itemAt] at h

/-- The order of the C++ list: by kind, then index. -/
def KindIdxLt (a b : Item × Key) : Prop :=
  a.2.2.2.1 < b.2.2.2.1 ∨ (a.2.2.2.1 = b.2.2.2.1 ∧ a.2.2.2.2 < b.2.2.2.2)

/-- Within one kind, the C++ list is ordered by index. -/
theorem seg_pairwise {α : Type} (k : Nat) (f : α → Item) (g : α → Nat × Nat) (l : List α) :
    ((indexed 0 l).map (fun p => (f p.1, ((g p.1).1, (g p.1).2, k, p.2)))).Pairwise KindIdxLt := by
  rw [List.pairwise_map]
  refine (indexed_pairwise 0 l).imp ?_
  intro a b h
  exact Or.inr ⟨rfl, h⟩

/-- All items of one segment have its kind. -/
theorem seg_kind {α : Type} {k : Nat} {f : α → Item × Key} {l : List α} {p : Item × Key}
    (h : p ∈ l.map f) (hf : ∀ q, (f q).2.2.2.1 = k) : p.2.2.2.1 = k := by
  simp only [List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  exact hf _

/-- The keys of `keyedItems` are distinct. -/
theorem keyedItems_pairwise (m : Module) : (keyedItems m).Pairwise (fun a b => a.2 ≠ b.2) := by
  have h : (keyedItems m).Pairwise KindIdxLt := by
    simp only [keyedItems, List.pairwise_append]
    refine ⟨⟨⟨⟨⟨seg_pairwise 0 Item.const (fun d => (d.line, d.column)) _,
      seg_pairwise 1 Item.var (fun d => (d.line, d.column)) _, ?_⟩,
      seg_pairwise 2 Item.defn (fun d => (d.line, d.column)) _, ?_⟩,
      seg_pairwise 3 Item.assume (fun d => (d.line, d.column)) _, ?_⟩,
      seg_pairwise 4 Item.inst (fun d => (d.line, d.column)) _, ?_⟩,
      seg_pairwise 5 Item.named (fun d => (d.line, d.column)) _, ?_⟩
    all_goals intro a ha b hb
    all_goals try simp only [List.mem_append] at ha
    all_goals left
    all_goals rw [seg_kind hb (fun _ => rfl)]
    all_goals repeat' rcases ha with ha | ha
    all_goals rw [seg_kind ha (fun _ => rfl)]
    all_goals decide
  refine h.imp ?_
  intro a b hab heq
  simp only [KindIdxLt, heq] at hab
  omega

/-! ## The checks of module items -/

/-- Membership of a pair found by `find?`. -/
theorem find_mem {vis : Syms} {n : String} {f : Sym → Bool} {p : String × Sym}
    (h : vis.find? (fun q => q.1 == n && f q.2) = some p) : (n, p.2) ∈ vis ∧ f p.2 = true := by
  have h1 := List.find?_some h
  have hp := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  refine ⟨?_, h1.2⟩
  rw [← h1.1]
  exact hp

/-- No pair that `find?` rejects. -/
theorem find_none {vis : Syms} {n : String} {f : Sym → Bool}
    (h : vis.find? (fun q => q.1 == n && f q.2) = none) : ∀ s, (n, s) ∈ vis → f s = false := by
  intro s hs
  have := List.find?_eq_none.1 h _ hs
  simpa using this

/-- What `redefCheck` accepts. -/
theorem redefCheck_ok (m : Module) (vis : Syms) (it : Item) (n : String) (k : SymKind)
    (h : redefCheck m vis it n k = .ok ()) :
    isCoreName n = false ∧ ∀ s, (n, s) ∈ vis → clash k s = false := by
  unfold redefCheck at h
  by_cases hc : isCoreName n = true
  · simp [hc, throw_ok'] at h
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    split at h
    · simp [throw_ok'] at h
    · rename_i hf
      exact ⟨by simpa using hc, find_none hf⟩

/-- An error of `redefCheck` is a conflict with a core name or a visible symbol. -/
theorem redefCheck_err (m : Module) (vis : Syms) (it : Item) (n : String) (k : SymKind)
    (err : Error) (h : redefCheck m vis it n k = .error err) :
    (isCoreName n = true ∧ err = redefError m it n builtinDesc) ∨
    ∃ s, (n, s) ∈ vis ∧ clash k s = true ∧ err = redefError m it n (symDesc m s) := by
  unfold redefCheck at h
  by_cases hc : isCoreName n = true
  · simp only [hc, ite_true, throw_err'] at h
    exact Or.inl ⟨hc, h.symm⟩
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i p hf
      rw [throw_err'] at h
      obtain ⟨h1, h2⟩ := find_mem hf
      exact Or.inr ⟨p.2, h1, h2, h.symm⟩
    · simp [pure_err'] at h

/-- `checkSubsts` accepts each substitution. -/
theorem checkSubsts_ok (m : Module) (vis : Syms) :
    ∀ ss, checkSubsts m vis ss = .ok () → ∀ s ∈ ss, checkExpr m none vis [] s.2 = .ok ()
  | [] => by simp
  | s :: ss => by
    simp only [checkSubsts, bind_ok_unit, List.mem_cons, forall_eq_or_imp]
    rintro ⟨h1, h2⟩
    exact ⟨h1, checkSubsts_ok m vis ss h2⟩

/-- An error of `checkSubsts` is the error of a substitution. -/
theorem checkSubsts_err (m : Module) (vis : Syms) (err : Error) :
    ∀ ss, checkSubsts m vis ss = .error err → ∃ s ∈ ss, checkExpr m none vis [] s.2 = .error err
  | [] => by simp [checkSubsts, pure_err']
  | s :: ss => by
    simp only [checkSubsts, bind_err_unit]
    rintro (h | ⟨_, h⟩)
    · exact ⟨s, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h'⟩ := checkSubsts_err m vis err ss h
      exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩

/-- What `checkTargets` accepts: every target is a declaration of the
instantiated module, and none is repeated. -/
theorem checkTargets_ok (m : Module) (it : Item) (M : String) (ex : Syms) :
    ∀ (ps : List (String × Node)) (seen : List String),
      checkTargets m it M ex seen ps = .ok () →
      (∀ p ∈ ps, ∃ s, (p.1, s) ∈ ex ∧ s.kind.isDecl = true) ∧
      (∀ pre p post, ps = pre ++ p :: post → p.1 ∉ seen ++ pre.map (·.1))
  | [], _ => by
    intro _
    exact ⟨by simp, fun pre p post h => by simp at h⟩
  | p :: ps, seen => by
    simp only [checkTargets]
    split
    · simp [throw_ok']
    · rename_i hlegal
      split
      · simp [throw_ok']
      · rename_i hdup
        intro h
        obtain ⟨h1, h2⟩ := checkTargets_ok m it M ex ps _ h
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, Bool.and_eq_true,
              beq_iff_eq] at hlegal
            obtain ⟨r, hr, h3, h4⟩ := hlegal
            exact ⟨r.2, by rw [← h3]; exact hr, h4⟩
          · exact h1 q hq
        · intro pre q post hs
          rw [List.cons_eq_append_iff] at hs
          rcases hs with ⟨rfl, hs⟩ | ⟨pre', rfl, hs⟩
          · simp at hs
            obtain ⟨rfl, rfl⟩ := hs
            simpa using hdup
          · have := h2 pre' q post hs
            simpa [List.append_assoc] using this

/-- An error of `checkTargets` is an illegal or a repeated target. -/
theorem checkTargets_err (m : Module) (it : Item) (M : String) (ex : Syms) (err : Error) :
    ∀ (ps : List (String × Node)) (seen : List String),
      checkTargets m it M ex seen ps = .error err →
      (∃ p ∈ ps, (¬∃ s, (p.1, s) ∈ ex ∧ s.kind.isDecl = true) ∧
        err = illegalSubstError m it p.1 M) ∨
      (∃ pre p post, ps = pre ++ p :: post ∧ p.1 ∈ seen ++ pre.map (·.1) ∧
        err = dupSubstError m it p.1)
  | [], _ => by simp [checkTargets, pure_err']
  | p :: ps, seen => by
    simp only [checkTargets]
    split
    · rename_i hlegal
      intro h
      rw [throw_err'] at h
      refine Or.inl ⟨p, List.mem_cons_self, ?_, h.symm⟩
      rintro ⟨s, hs, hd⟩
      simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq,
        not_and] at hlegal
      exact absurd hd (by simpa using hlegal _ hs rfl)
    · split
      · rename_i hdup
        intro h
        rw [throw_err'] at h
        exact Or.inr ⟨[], p, ps, rfl, by simpa using hdup, h.symm⟩
      · intro h
        rcases checkTargets_err m it M ex err ps _ h with ⟨q, hq, h1, h2⟩ |
            ⟨pre, q, post, h1, h2, h3⟩
        · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
        · exact Or.inr ⟨p :: pre, q, post, by simp [h1],
            by simpa [List.append_assoc] using h2, h3⟩

/-- What `checkMissing` accepts: the declarations without a target are
visible. -/
theorem checkMissing_ok (m : Module) (vis : Syms) (it : Item) (targets : List String) :
    ∀ ex, checkMissing m vis it targets ex = .ok () →
      ∀ q ∈ ex, q.2.kind.isDecl = true → q.1 ∉ targets → isVisible vis [] q.1 = true
  | [] => by simp
  | q :: qs => by
    simp only [checkMissing]
    split
    · simp [throw_ok']
    · rename_i hq
      intro h q' hq'
      rcases List.mem_cons.1 hq' with rfl | hq'
      · intro h1 h2
        simp [h1] at hq
        exact hq h2
      · exact checkMissing_ok m vis it targets qs h q' hq'

/-- An error of `checkMissing` is a declaration without a target that is not
visible. -/
theorem checkMissing_err (m : Module) (vis : Syms) (it : Item) (targets : List String)
    (err : Error) : ∀ ex, checkMissing m vis it targets ex = .error err →
      ∃ q ∈ ex, q.2.kind.isDecl = true ∧ q.1 ∉ targets ∧ isVisible vis [] q.1 = false ∧
        err = missingSubstError m it q.1 q.2.origin
  | [] => by simp [checkMissing, pure_err']
  | q :: qs => by
    simp only [checkMissing]
    split
    · rename_i hq
      intro h
      rw [throw_err'] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
      exact ⟨q, List.mem_cons_self, hq.1.1, by simpa using hq.1.2, hq.2, h.symm⟩
    · intro h
      obtain ⟨q', hq', h1⟩ := checkMissing_err m vis it targets err qs h
      exact ⟨q', List.mem_cons_of_mem _ hq', h1⟩

/-- What `checkInstConflicts` accepts: the imported definitions agree with
the visible symbols of the same name. -/
theorem checkInstConflicts_ok (m : Module) (vis : Syms) (it : Item) (M : String) :
    ∀ ex, checkInstConflicts m vis it M ex = .ok () →
      ∀ q ∈ ex, q.2.kind.isDecl = false → ∀ s', (q.1, s') ∈ vis →
        s'.kind = q.2.kind ∧ s'.arity = q.2.arity
  | [] => by simp
  | q :: qs => by
    simp only [checkInstConflicts]
    split
    · rename_i hd
      intro h q' hq'
      rcases List.mem_cons.1 hq' with rfl | hq'
      · intro h1; simp [hd] at h1
      · exact checkInstConflicts_ok m vis it M qs h q' hq'
    · rename_i hd
      split
      · simp [throw_ok']
      · rename_i hf
        intro h q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · intro _ s' hs'
          have := find_none (f := fun s => decide (s.kind ≠ q'.2.kind) ||
            decide (s.arity ≠ q'.2.arity)) hf s' hs'
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at this
          exact this
        · exact checkInstConflicts_ok m vis it M qs h q' hq'

/-- An error of `checkInstConflicts` is an imported definition that conflicts
with a visible symbol. -/
theorem checkInstConflicts_err (m : Module) (vis : Syms) (it : Item) (M : String)
    (err : Error) : ∀ ex, checkInstConflicts m vis it M ex = .error err →
      ∃ q ∈ ex, q.2.kind.isDecl = false ∧ ∃ s', (q.1, s') ∈ vis ∧
        (s'.kind ≠ q.2.kind ∨ s'.arity ≠ q.2.arity) ∧
        err = importError m it.line it.column "INSTANCE" M q.1 (symDesc m s')
  | [] => by simp [checkInstConflicts, pure_err']
  | q :: qs => by
    simp only [checkInstConflicts]
    split
    · intro h
      obtain ⟨q', hq', h1⟩ := checkInstConflicts_err m vis it M err qs h
      exact ⟨q', List.mem_cons_of_mem _ hq', h1⟩
    · rename_i hd
      split
      · rename_i p hf
        intro h
        rw [throw_err'] at h
        obtain ⟨h1, h2⟩ := find_mem (f := fun s => decide (s.kind ≠ q.2.kind) ||
          decide (s.arity ≠ q.2.arity)) hf
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
        exact ⟨q, List.mem_cons_self, by simpa using hd, p.2, h1, h2, h.symm⟩
      · intro h
        obtain ⟨q', hq', h1⟩ := checkInstConflicts_err m vis it M err qs h
        exact ⟨q', List.mem_cons_of_mem _ hq', h1⟩

/-- What `checkExtConflicts` accepts: the symbols agree in class with the
visible symbols of the same name. -/
theorem checkExtConflicts_ok (m : Module) (e : String) (vis : Syms) :
    ∀ ex, checkExtConflicts m e vis ex = .ok () →
      ∀ q ∈ ex, ∀ s', (q.1, s') ∈ vis → s'.kind.cls = q.2.kind.cls
  | [] => by simp
  | q :: qs => by
    simp only [checkExtConflicts]
    split
    · simp [throw_ok']
    · rename_i hf
      intro h q' hq'
      rcases List.mem_cons.1 hq' with rfl | hq'
      · intro s' hs'
        have := find_none (f := fun s => decide (s.kind.cls ≠ q'.2.kind.cls)) hf s' hs'
        simpa using this
      · exact checkExtConflicts_ok m e vis qs h q' hq'

/-- An error of `checkExtConflicts` is a symbol that conflicts in class with
a visible symbol. -/
theorem checkExtConflicts_err (m : Module) (e : String) (vis : Syms) (err : Error) :
    ∀ ex, checkExtConflicts m e vis ex = .error err →
      ∃ q ∈ ex, ∃ s', (q.1, s') ∈ vis ∧ s'.kind.cls ≠ q.2.kind.cls ∧
        err = importError m m.line 1 "EXTENDS" e q.1 (symDesc m s')
  | [] => by simp [checkExtConflicts, pure_err']
  | q :: qs => by
    simp only [checkExtConflicts]
    split
    · rename_i p hf
      intro h
      rw [throw_err'] at h
      obtain ⟨h1, h2⟩ := find_mem (f := fun s => decide (s.kind.cls ≠ q.2.kind.cls)) hf
      exact ⟨q, List.mem_cons_self, p.2, h1, by simpa using h2, h.symm⟩
    · intro h
      obtain ⟨q', hq', h1⟩ := checkExtConflicts_err m e vis err qs h
      exact ⟨q', List.mem_cons_of_mem _ hq', h1⟩

/-- `processExtends` with the exports `exs`: it returns all of them, and each
EXTENDS module agrees with the earlier ones. -/
theorem processExtends_ok (ms : List Module) (m : Module) (exs : String → Syms) :
    ∀ (es : List String) (vis r : Syms), (∀ e ∈ es, exportsOf ms e = some (exs e)) →
      processExtends ms m vis es = .ok r →
      r = vis ++ es.flatMap exs ∧
      ∀ pre e post, es = pre ++ e :: post →
        checkExtConflicts m e (vis ++ pre.flatMap exs) (exs e) = .ok ()
  | [], vis, r, _ => by
    simp only [processExtends, pure_ok']
    rintro rfl
    exact ⟨by simp, fun pre e post h => by simp at h⟩
  | e :: es, vis, r, hex => by
    simp only [processExtends, hex e List.mem_cons_self, bind_ok]
    rintro ⟨⟨⟩, h1, h2⟩
    obtain ⟨h3, h4⟩ := processExtends_ok ms m exs es _ r
      (fun e' he' => hex e' (List.mem_cons_of_mem _ he')) h2
    refine ⟨by simp [h3], ?_⟩
    intro pre e0 post h
    rw [List.cons_eq_append_iff] at h
    rcases h with ⟨rfl, h⟩ | ⟨pre', rfl, h⟩
    · simp at h; obtain ⟨rfl, rfl⟩ := h; simpa using h1
    · have := h4 pre' e0 post h
      simpa [List.append_assoc] using this

/-- An error of `processExtends` is an error of the conflict check of one
EXTENDS module. -/
theorem processExtends_err (ms : List Module) (m : Module) (exs : String → Syms) (err : Error) :
    ∀ (es : List String) (vis : Syms), (∀ e ∈ es, exportsOf ms e = some (exs e)) →
      processExtends ms m vis es = .error err →
      ∃ pre e post, es = pre ++ e :: post ∧
        checkExtConflicts m e (vis ++ pre.flatMap exs) (exs e) = .error err
  | [], vis, _ => by simp [processExtends, pure_err']
  | e :: es, vis, hex => by
    simp only [processExtends, hex e List.mem_cons_self, bind_err_unit]
    rintro (h | ⟨_, h⟩)
    · exact ⟨[], e, es, rfl, by simpa using h⟩
    · obtain ⟨pre, e0, post, h1, h2⟩ := processExtends_err ms m exs err es _
        (fun e' he' => hex e' (List.mem_cons_of_mem _ he')) h
      exact ⟨e :: pre, e0, post, by simp [h1], by simpa [List.append_assoc] using h2⟩

/-! ## Module items -/

/-- The symbols that the items `l` add to `visible`. -/
def intros (ms : List Module) (m : Module) (l : List Item) : Syms :=
  l.flatMap (fun it => (itemIntro ms m it).getD [])

/-- If `processItems` succeeds, each item is accepted with the symbols
introduced by the items before it. -/
theorem processItems_ok (ms : List Module) (m : Module) :
    ∀ (L : List (Item × Key)) (vis : Syms), (∀ p ∈ L, (itemIntro ms m p.1).isSome) →
      processItems ms m vis (L.map (·.1)) = .ok () →
        ∀ pre p post, L = pre ++ p :: post →
          checkItem ms m (vis ++ intros ms m (pre.map (·.1))) p.1 = .ok ()
  | [], vis, _ => by
    intro _ pre p post h
    simp at h
  | p :: L, vis, hs => by
    obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.1 (hs p (by simp))
    simp only [List.map_cons, processItems, hns, bind_ok_unit]
    rintro ⟨h1, h2⟩ pre q post h
    rw [List.cons_eq_append_iff] at h
    rcases h with ⟨rfl, h⟩ | ⟨pre', rfl, h⟩
    · simp at h; obtain ⟨rfl, rfl⟩ := h; simpa [intros] using h1
    · have := processItems_ok ms m L (vis ++ ns) (fun q hq => hs q (by simp [hq])) h2 pre' q post h
      simpa [intros, hns] using this

/-- An error of `processItems` is the error of an item, with the symbols
introduced before it. -/
theorem processItems_err (ms : List Module) (m : Module) (err : Error) :
    ∀ (L : List (Item × Key)) (vis : Syms), (∀ p ∈ L, (itemIntro ms m p.1).isSome) →
      processItems ms m vis (L.map (·.1)) = .error err →
        ∃ pre p post, L = pre ++ p :: post ∧
          checkItem ms m (vis ++ intros ms m (pre.map (·.1))) p.1 = .error err
  | [], vis, _ => by simp [processItems, pure_err']
  | p :: L, vis, hs => by
    obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.1 (hs p (by simp))
    simp only [List.map_cons, processItems, hns, bind_err_unit]
    rintro (h | ⟨_, h⟩)
    · exact ⟨[], p, L, rfl, by simpa [intros] using h⟩
    · obtain ⟨pre, q, post, h1, h2⟩ :=
        processItems_err ms m err L (vis ++ ns) (fun q hq => hs q (by simp [hq])) h
      exact ⟨p :: pre, q, post, by simp [h1], by simpa [intros, hns] using h2⟩

/-- The checker context of an item is `ItemCtx`, if `vis` are the
module-level symbols visible there. -/
theorem item_ctx (ms : List Module) (m : Module) (k i : Nat) (vis : Syms)
    (hvis : ∀ n s, (n, s) ∈ vis ↔ ModBinding ms m k i n s) :
    ctxOf m vis [] = ItemCtx ms m k i := by
  funext n d
  simp [ctxOf, ItemCtx, hvis]

/-- The conditions of `ModuleWellScoped` for the item `(k, i)`. -/
def ItemGood (ms : List Module) (m : Module) (k i : Nat) : Prop :=
  (∀ Γ' p, ItemOcc ms m k i Γ' p → PointOk Γ' p) ∧
  (∀ n d, ¬Redefines ms m k i n d) ∧
  (∀ ins n s s', m.itemAt k i = some (.inst ins) → Exported ms ins.module n s →
    s.kind.isDecl = false → ModBinding ms m k i n s' →
    s'.kind = s.kind ∧ s'.arity = s.arity) ∧
  (∀ it M subs, m.itemAt k i = some it → it.instOf = some (M, subs) →
    (∀ p ∈ subs, ∃ s, Decl ms M p.1 s) ∧
    (∀ pre p post, subs = pre ++ p :: post → p.1 ∉ pre.map (·.1)) ∧
    (∀ n s, Decl ms M n s → n ∉ subs.map (·.1) → ∃ d, ItemCtx ms m k i n d))

/-- An instance item is in the list of instances. -/
theorem itemAt_inst {m : Module} {k i : Nat} {ins : Instance}
    (h : m.itemAt k i = some (.inst ins)) : ins ∈ m.instances := by
  match k, h with
  | 0, h | 1, h | 2, h | 3, h | 5, h =>
    simp [Module.itemAt, Option.map_eq_some_iff] at h
  | 4, h =>
    simp only [Module.itemAt, Option.map_eq_some_iff, Item.inst.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact List.mem_of_getElem? hx
  | k + 6, h => simp [Module.itemAt] at h

/-- A named instance item is in the list of named instances. -/
theorem itemAt_named {m : Module} {k i : Nat} {d : Definition}
    (h : m.itemAt k i = some (.named d)) : d ∈ m.namedInstances := by
  match k, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h =>
    simp [Module.itemAt, Option.map_eq_some_iff] at h
  | 5, h =>
    simp only [Module.itemAt, Option.map_eq_some_iff, Item.named.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact List.mem_of_getElem? hx
  | k + 6, h => simp [Module.itemAt] at h

/-- The exports of the instantiated module of an item of a checked module. -/
theorem inst_exports (ms : List Module) (m : Module) (hc : Checked ms m) {k i : Nat}
    {it : Item} {M : String} {subs : List (String × Node)} (hit : m.itemAt k i = some it)
    (hio : it.instOf = some (M, subs)) :
    ∃ ex, exportsOf ms M = some ex ∧ ∀ n s, (n, s) ∈ ex ↔ Exported ms M n s := by
  apply exportsOf_spec ms M
  apply hc
  simp only [Module.imports, List.mem_append, List.mem_map]
  cases it with
  | inst ins =>
    simp only [Item.instOf, Option.some.injEq, Prod.mk.injEq] at hio
    obtain ⟨rfl, rfl⟩ := hio
    exact Or.inl (Or.inr ⟨ins, itemAt_inst hit, rfl⟩)
  | named d =>
    simp only [Item.instOf, Option.some.injEq, Prod.mk.injEq] at hio
    obtain ⟨rfl, rfl⟩ := hio
    exact Or.inr ⟨d, itemAt_named hit, rfl⟩
  | _ => simp [Item.instOf] at hio

/-- The substitution conditions, from the checks of an instance item. -/
theorem substs_good (ms : List Module) (m : Module) (k i : Nat) (vis : Syms) (it : Item)
    (M : String) (subs : List (String × Node)) (ex : Syms)
    (hex : ∀ n s, (n, s) ∈ ex ↔ Exported ms M n s)
    (hctx : ctxOf m vis [] = ItemCtx ms m k i)
    (h1 : checkTargets m it M ex [] subs = .ok ())
    (h2 : checkMissing m vis it (subs.map (·.1)) ex = .ok ()) :
    (∀ p ∈ subs, ∃ s, Decl ms M p.1 s) ∧
    (∀ pre p post, subs = pre ++ p :: post → p.1 ∉ pre.map (·.1)) ∧
    (∀ n s, Decl ms M n s → n ∉ subs.map (·.1) → ∃ d, ItemCtx ms m k i n d) := by
  obtain ⟨h3, h4⟩ := checkTargets_ok m it M ex subs [] h1
  refine ⟨fun p hp => ?_, fun pre p post hs => by simpa using h4 pre p post hs, ?_⟩
  · obtain ⟨s, hs, hd⟩ := h3 p hp
    exact ⟨s, (hex _ _).1 hs, hd⟩
  · intro n s ⟨he, hd⟩ hn
    have := checkMissing_ok m vis it _ ex h2 (n, s) ((hex _ _).2 he) hd hn
    rw [isVisible_iff m vis [] n, hctx] at this
    exact this

/-- No redefinition by an item whose name the checker accepted. -/
theorem no_redef (ms : List Module) (m : Module) (k i : Nat) (vis : Syms) (it : Item)
    (hit : m.itemAt k i = some it) (hvis : ∀ n s, (n, s) ∈ vis ↔ ModBinding ms m k i n s)
    (h : ∀ n kd, it.declKind = some (n, kd) →
      isCoreName n = false ∧ ∀ s, (n, s) ∈ vis → clash kd s = false) :
    ∀ n d, ¬Redefines ms m k i n d := by
  rintro n d ⟨it', kd, hit', hdk, hr⟩
  rw [hit] at hit'
  cases hit'
  obtain ⟨h1, h2⟩ := h n kd hdk
  rcases hr with ⟨hc, _⟩ | ⟨s, hs, hcl, _⟩
  · simp [h1] at hc
  · simp [h2 s ((hvis n s).2 hs)] at hcl

/-- An accepted item satisfies the conditions of the specification. -/
theorem checkItem_good (ms : List Module) (m : Module) (hc : Checked ms m) (k i : Nat)
    (it : Item) (vis : Syms) (hit : m.itemAt k i = some it)
    (hvis : ∀ n s, (n, s) ∈ vis ↔ ModBinding ms m k i n s)
    (h : checkItem ms m vis it = .ok ()) : ItemGood ms m k i := by
  have hctx := item_ctx ms m k i vis hvis
  have hnoinst : (∀ ins, it ≠ .inst ins) → ∀ ins n s s', m.itemAt k i = some (.inst ins) →
      Exported ms ins.module n s → s.kind.isDecl = false → ModBinding ms m k i n s' →
      s'.kind = s.kind ∧ s'.arity = s.arity := by
    intro hn ins _ _ _ h' _ _ _
    rw [hit] at h'
    exact absurd (Option.some.inj h') (hn ins)
  have hnosub : it.instOf = none → ∀ it' M subs, m.itemAt k i = some it' →
      it'.instOf = some (M, subs) →
      (∀ p ∈ subs, ∃ s, Decl ms M p.1 s) ∧
      (∀ pre p post, subs = pre ++ p :: post → p.1 ∉ pre.map (·.1)) ∧
      (∀ n s, Decl ms M n s → n ∉ subs.map (·.1) → ∃ d, ItemCtx ms m k i n d) := by
    intro hn it' M subs h' hio
    rw [hit] at h'
    cases h'
    simp [hn] at hio
  cases it with
  | const d =>
    refine ⟨fun Γ' p hocc => by simp [ItemOcc, hit] at hocc, no_redef ms m k i vis _ hit hvis ?_,
      hnoinst (by simp), hnosub rfl⟩
    intro n kd hdk
    simp only [Item.declKind, Option.some.injEq, Prod.mk.injEq] at hdk
    obtain ⟨rfl, rfl⟩ := hdk
    exact redefCheck_ok m vis _ _ _ h
  | var d =>
    refine ⟨fun Γ' p hocc => by simp [ItemOcc, hit] at hocc, no_redef ms m k i vis _ hit hvis ?_,
      hnoinst (by simp), hnosub rfl⟩
    intro n kd hdk
    simp only [Item.declKind, Option.some.injEq, Prod.mk.injEq] at hdk
    obtain ⟨rfl, rfl⟩ := hdk
    exact redefCheck_ok m vis _ _ _ h
  | defn d =>
    simp only [checkItem] at h
    by_cases hk : d.kind = .inst
    · refine ⟨fun Γ' p hocc => ?_, no_redef ms m k i vis _ hit hvis ?_, hnoinst (by simp),
        hnosub rfl⟩
      · simp only [ItemOcc, hit] at hocc
        have : checkDef m none vis [] d = .ok () := by
          obtain ⟨dk, dn, dp, db, dbody, dl, dline, dcol, dim, dsub⟩ := d
          simp only [Definition.kind] at hk
          subst hk
          rfl
        exact occ_good m none hocc vis [] hctx.symm this
      · intro n kd hdk
        simp [Item.declKind, hk] at hdk
    · simp only [hk, ite_false, bind_ok_unit] at h
      refine ⟨fun Γ' p hocc => ?_, no_redef ms m k i vis _ hit hvis ?_, hnoinst (by simp),
        hnosub rfl⟩
      · simp only [ItemOcc, hit] at hocc
        exact occ_good m _ hocc vis [] hctx.symm h.1
      · intro n kd hdk
        simp only [Item.declKind, hk, ite_false, Option.some.injEq, Prod.mk.injEq] at hdk
        obtain ⟨rfl, rfl⟩ := hdk
        exact redefCheck_ok m vis _ _ _ h.2
  | assume a =>
    simp only [checkItem, bind_ok_unit] at h
    refine ⟨fun Γ' p hocc => ?_, no_redef ms m k i vis _ hit hvis ?_, hnoinst (by simp),
      hnosub rfl⟩
    · simp only [ItemOcc, hit] at hocc
      exact occ_good m none hocc vis [] hctx.symm h.1
    · intro n kd hdk
      by_cases hn : a.name = ""
      · simp [Item.declKind, hn] at hdk
      · simp only [Item.declKind, hn, ite_false, Option.some.injEq, Prod.mk.injEq] at hdk
        obtain ⟨rfl, rfl⟩ := hdk
        simp only [hn, ite_false] at h
        exact redefCheck_ok m vis _ _ _ h.2
  | inst ins =>
    obtain ⟨ex, hex, hexs⟩ := inst_exports ms m hc hit (rfl : (Item.inst ins).instOf = _)
    simp only [checkItem, hex, bind_ok_unit] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨fun Γ' p hocc => ?_, no_redef ms m k i vis _ hit hvis ?_, ?_, ?_⟩
    · simp only [ItemOcc, hit] at hocc
      obtain ⟨s, hs, hocc⟩ := hocc
      exact occ_good m none hocc vis [] hctx.symm (checkSubsts_ok m vis _ h1 s hs)
    · intro n kd hdk
      simp [Item.declKind] at hdk
    · intro ins' n s s' h' he hd hb
      rw [hit] at h'
      cases h'
      exact checkInstConflicts_ok m vis _ _ ex h4 (n, s) ((hexs n s).2 he) hd s' ((hvis n s').2 hb)
    · intro it' M subs h' hio
      rw [hit] at h'
      cases h'
      simp only [Item.instOf, Option.some.injEq, Prod.mk.injEq] at hio
      obtain ⟨rfl, rfl⟩ := hio
      exact substs_good ms m k i vis _ _ _ ex hexs hctx h2 h3
  | named d =>
    obtain ⟨ex, hex, hexs⟩ := inst_exports ms m hc hit (rfl : (Item.named d).instOf = _)
    simp only [checkItem, hex, bind_ok_unit] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨fun Γ' p hocc => ?_, no_redef ms m k i vis _ hit hvis ?_, hnoinst (by simp), ?_⟩
    · simp only [ItemOcc, hit] at hocc
      obtain ⟨s, hs, hocc⟩ := hocc
      exact occ_good m none hocc vis [] hctx.symm (checkSubsts_ok m vis _ h1 s hs)
    · intro n kd hdk
      simp only [Item.declKind, Option.some.injEq, Prod.mk.injEq] at hdk
      obtain ⟨rfl, rfl⟩ := hdk
      exact redefCheck_ok m vis _ _ _ h4
    · intro it' M subs h' hio
      rw [hit] at h'
      cases h'
      simp only [Item.instOf, Option.some.injEq, Prod.mk.injEq] at hio
      obtain ⟨rfl, rfl⟩ := hio
      exact substs_good ms m k i vis _ _ _ ex hexs hctx h2 h3

/-- A justified error at a point of an item is a violation. -/
theorem pointErr_violation (ms : List Module) (m : Module) {k i : Nat} {it : Item}
    (hit : m.itemAt k i = some it) {Γ' : Ctx} {p : Point} {err : Error}
    (hocc : ItemOcc ms m k i Γ' p) (h : PointErr m it.self Γ' err p) :
    ModViolation ms m err := by
  cases p with
  | ref x =>
    obtain ⟨r, hr, h1, rfl⟩ := h
    exact .unknown hit hocc hr h1
  | bind s =>
    obtain ⟨d, h1, rfl⟩ := h
    exact .shadow hocc h1

/-- An error of `redefCheck` for the name of an item is a violation. -/
theorem redef_violation (ms : List Module) (m : Module) {k i : Nat} {it : Item} {vis : Syms}
    (hit : m.itemAt k i = some it) (hvis : ∀ n s, (n, s) ∈ vis ↔ ModBinding ms m k i n s)
    {n : String} {kd : SymKind} (hdk : it.declKind = some (n, kd)) {err : Error}
    (h : redefCheck m vis it n kd = .error err) : ModViolation ms m err := by
  rcases redefCheck_err m vis it n kd err h with ⟨hc, rfl⟩ | ⟨s, hs, hcl, rfl⟩
  · exact .redef hit ⟨it, kd, hit, hdk, Or.inl ⟨hc, rfl⟩⟩
  · exact .redef hit ⟨it, kd, hit, hdk, Or.inr ⟨s, (hvis n s).1 hs, hcl, rfl⟩⟩

/-- An error in the substitution checks of an instance item is a violation. -/
theorem substs_violation (ms : List Module) (m : Module) {k i : Nat} {it : Item} {vis : Syms}
    (hit : m.itemAt k i = some it) {M : String} {subs : List (String × Node)}
    (hio : it.instOf = some (M, subs)) {ex : Syms}
    (hex : ∀ n s, (n, s) ∈ ex ↔ Exported ms M n s)
    (hctx : ctxOf m vis [] = ItemCtx ms m k i) {err : Error}
    (h : checkTargets m it M ex [] subs = .error err ∨
      (checkTargets m it M ex [] subs = .ok () ∧
        checkMissing m vis it (subs.map (·.1)) ex = .error err)) :
    ModViolation ms m err := by
  rcases h with h | ⟨_, h⟩
  · rcases checkTargets_err m it M ex err subs [] h with ⟨p, hp, h1, rfl⟩ |
        ⟨pre, p, post, h1, h2, rfl⟩
    · refine .illegalSubst hit hio hp ?_
      rintro ⟨s, he, hd⟩
      exact h1 ⟨s, (hex _ _).2 he, hd⟩
    · exact .dupSubst hit hio h1 (by simpa using h2)
  · obtain ⟨q, hq, h1, h2, h3, rfl⟩ := checkMissing_err m vis it _ err ex h
    refine .missingSubst hit hio ⟨(hex _ _).1 hq, h1⟩ h2 ?_
    rw [← hctx, ← isVisible_iff m vis [] q.1]
    simp [h3]

/-- An error of `checkItem` is a violation. -/
theorem checkItem_bad (ms : List Module) (m : Module) (hc : Checked ms m) (k i : Nat)
    (it : Item) (vis : Syms) (hit : m.itemAt k i = some it)
    (hvis : ∀ n s, (n, s) ∈ vis ↔ ModBinding ms m k i n s) (err : Error)
    (h : checkItem ms m vis it = .error err) : ModViolation ms m err := by
  have hctx := item_ctx ms m k i vis hvis
  have hexpr : ∀ e, checkExpr m none vis [] e = .error err →
      ∃ Γ' p, Occ (ItemCtx ms m k i) (.node e) Γ' p ∧ PointErr m none Γ' err p :=
    fun e he => by
      have := errBad m none e vis [] err he
      rw [hctx] at this
      exact this
  cases it with
  | const d => exact redef_violation ms m hit hvis rfl h
  | var d => exact redef_violation ms m hit hvis rfl h
  | defn d =>
    simp only [checkItem] at h
    by_cases hk : d.kind = .inst
    · simp [hk, pure_err'] at h
    · simp only [hk, ite_false, bind_err_unit] at h
      rcases h with h | ⟨_, h⟩
      · have := def_bad m _ vis [] d err (fun _ _ s _ => errBad m _ s) (fun o _ => errBad m _ o) h
        rw [hctx] at this
        obtain ⟨Γ', p, h1, h2⟩ := this
        exact pointErr_violation ms m hit (by simpa [ItemOcc, hit] using h1) h2
      · exact redef_violation ms m hit hvis (by simp [Item.declKind, hk]) h
  | assume a =>
    simp only [checkItem, bind_err_unit] at h
    rcases h with h | ⟨_, h⟩
    · obtain ⟨Γ', p, h1, h2⟩ := hexpr _ h
      exact pointErr_violation ms m hit (by simpa [ItemOcc, hit] using h1) h2
    · by_cases hn : a.name = ""
      · simp [hn, pure_err'] at h
      · simp only [hn, ite_false] at h
        exact redef_violation ms m hit hvis (by simp [Item.declKind, hn]) h
  | inst ins =>
    obtain ⟨ex, hex, hexs⟩ := inst_exports ms m hc hit (rfl : (Item.inst ins).instOf = _)
    simp only [checkItem, hex, bind_err_unit] at h
    rcases h with h | ⟨_, h | ⟨h0, h | ⟨_, h⟩⟩⟩
    · obtain ⟨s, hs, h⟩ := checkSubsts_err m vis err _ h
      obtain ⟨Γ', p, h1, h2⟩ := hexpr _ h
      exact pointErr_violation ms m hit (by simp only [ItemOcc, hit]; exact ⟨s, hs, h1⟩) h2
    · exact substs_violation ms m hit rfl hexs hctx (Or.inl h)
    · exact substs_violation ms m hit rfl hexs hctx (Or.inr ⟨h0, h⟩)
    · obtain ⟨q, hq, hd, s', hs', hne, rfl⟩ := checkInstConflicts_err m vis _ _ err ex h
      exact .instConflict hit ((hexs _ _).1 hq) hd ((hvis _ _).1 hs') hne
  | named d =>
    obtain ⟨ex, hex, hexs⟩ := inst_exports ms m hc hit (rfl : (Item.named d).instOf = _)
    simp only [checkItem, hex, bind_err_unit] at h
    rcases h with h | ⟨_, h | ⟨h0, h | ⟨_, h⟩⟩⟩
    · obtain ⟨s, hs, h⟩ := checkSubsts_err m vis err _ h
      obtain ⟨Γ', p, h1, h2⟩ := hexpr _ h
      exact pointErr_violation ms m hit (by simp only [ItemOcc, hit]; exact ⟨s, hs, h1⟩) h2
    · exact substs_violation ms m hit rfl hexs hctx (Or.inl h)
    · exact substs_violation ms m hit rfl hexs hctx (Or.inr ⟨h0, h⟩)
    · exact redef_violation ms m hit hvis rfl h

/-! ## Modules -/

/-- `itemIntro` computes `Introduces` for the items of a checked module. -/
theorem itemIntro_spec (ms : List Module) (m : Module) (hc : Checked ms m) {k i : Nat}
    {it : Item} (hit : m.itemAt k i = some it) :
    ∃ ns, itemIntro ms m it = some ns ∧ ∀ n s, (n, s) ∈ ns ↔ Introduces ms m it n s := by
  cases it with
  | const d => exact ⟨_, rfl, fun n s => by simp [Introduces, eq_comm]⟩
  | var d => exact ⟨_, rfl, fun n s => by simp [Introduces, eq_comm]⟩
  | defn d =>
    by_cases hk : d.kind = .inst
    · exact ⟨[], by simp [itemIntro, hk], fun n s => by simp [Introduces, hk]⟩
    · exact ⟨[(d.name, defSym m d)], by simp [itemIntro, hk],
        fun n s => by simp [Introduces, hk, eq_comm]⟩
  | assume a =>
    by_cases hn : a.name = ""
    · exact ⟨[], by simp [itemIntro, hn], fun n s => by simp [Introduces, hn]⟩
    · exact ⟨[(a.name, assumeSym m a)], by simp [itemIntro, hn],
        fun n s => by simp [Introduces, hn, eq_comm]⟩
  | inst ins =>
    obtain ⟨l, hl, hP⟩ := inst_exports ms m hc hit (rfl : (Item.inst ins).instOf = _)
    exact ⟨instPart l, by simp [itemIntro, hl], fun n s => by
      rw [instPart_mem, hP]; rfl⟩
  | named d => exact ⟨_, rfl, fun n s => by simp [Introduces, eq_comm]⟩

/-- The symbols that a list of items introduces. -/
theorem intros_mem (ms : List Module) (m : Module) (l : List Item)
    (h : ∀ it ∈ l, ∃ ns, itemIntro ms m it = some ns ∧ ∀ n s, (n, s) ∈ ns ↔ Introduces ms m it n s)
    (n : String) (s : Sym) : (n, s) ∈ intros ms m l ↔ ∃ it ∈ l, Introduces ms m it n s := by
  simp only [intros, List.mem_flatMap]
  constructor
  · rintro ⟨it, hit, hn⟩
    obtain ⟨ns, hns, hP⟩ := h it hit
    rw [hns, Option.getD_some] at hn
    exact ⟨it, hit, (hP n s).1 hn⟩
  · rintro ⟨it, hit, hn⟩
    obtain ⟨ns, hns, hP⟩ := h it hit
    exact ⟨it, hit, by rw [hns, Option.getD_some]; exact (hP n s).2 hn⟩

/-- The sorted items are strictly increasing and are exactly the items of the module. -/
theorem sorted_facts (m : Module) :
    (sortKeyed (keyedItems m)).Pairwise (fun a b => KeyLt a.2 b.2) ∧
    ∀ p, p ∈ sortKeyed (keyedItems m) ↔ ∃ k i it, m.itemAt k i = some it ∧ p = (it, it.key k i) :=
  ⟨sortKeyed_strict _ (keyedItems_pairwise m), fun p =>
    ((sortKeyed_perm _).mem_iff).trans (keyedItems_mem m p)⟩

/-- Unfolding of `ModBinding` for an existing item. -/
theorem modBinding_iff {ms : List Module} {m : Module} {k i : Nat} {it : Item} {n : String}
    {s : Sym} (hit : m.itemAt k i = some it) :
    ModBinding ms m k i n s ↔ (∃ e ∈ m.extends_, Exported ms e n s) ∨
      ∃ it' k' i', m.itemAt k' i' = some it' ∧ KeyLt (it'.key k' i') (it.key k i) ∧
        Introduces ms m it' n s := by
  unfold ModBinding
  constructor
  · rintro (h | ⟨it0, it', k', i', h0, h1, h2, h3⟩)
    · exact Or.inl h
    · rw [hit] at h0; cases h0; exact Or.inr ⟨it', k', i', h1, h2, h3⟩
  · rintro (h | ⟨it', k', i', h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨it, it', k', i', hit, h1, h2, h3⟩

/-- The `vis` of `processItems` at an item is `ModBinding` there. -/
theorem vis_at (ms : List Module) (m : Module) (hc : Checked ms m) (vis0 : Syms)
    (hvis0 : ∀ n s, (n, s) ∈ vis0 ↔ ∃ e ∈ m.extends_, Exported ms e n s)
    {pre post : List (Item × Key)} {k i : Nat} {it : Item}
    (hL : sortKeyed (keyedItems m) = pre ++ (it, it.key k i) :: post)
    (hit : m.itemAt k i = some it) :
    ∀ n s, (n, s) ∈ vis0 ++ intros ms m (pre.map (·.1)) ↔ ModBinding ms m k i n s := by
  obtain ⟨hs, hmem⟩ := sorted_facts m
  have hall : ∀ it' ∈ pre.map (·.1), ∃ ns, itemIntro ms m it' = some ns ∧
      ∀ n s, (n, s) ∈ ns ↔ Introduces ms m it' n s := by
    intro it' h'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h'
    obtain ⟨k', i', it'', h1, rfl⟩ := (hmem q).1 (by rw [hL]; simp [hq])
    exact itemIntro_spec ms m hc h1
  intro n s
  rw [List.mem_append, hvis0, intros_mem ms m _ hall]
  rw [modBinding_iff hit]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨it', h1, h2⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h1
    have hqL : q ∈ sortKeyed (keyedItems m) := by rw [hL]; simp [hq]
    obtain ⟨k', i', it'', h3, rfl⟩ := (hmem q).1 hqL
    exact ⟨it'', k', i', h3, (before_iff hs hL hqL).1 hq, h2⟩
  · rintro ⟨it', k', i', h1, h2, h3⟩
    have hqL := (hmem (it', it'.key k' i')).2 ⟨k', i', it', h1, rfl⟩
    exact ⟨it', List.mem_map.2 ⟨_, (before_iff hs hL hqL).2 h2, rfl⟩, h3⟩

/-- The exports of the EXTENDS modules of a checked module. -/
def extExports (ms : List Module) (e : String) : Syms := (exportsOf ms e).getD []

/-- The exports of the EXTENDS modules are computed. -/
theorem extExports_spec (ms : List Module) (m : Module) (hc : Checked ms m) :
    ∀ e ∈ m.extends_, exportsOf ms e = some (extExports ms e) ∧
      ∀ n s, (n, s) ∈ extExports ms e ↔ Exported ms e n s := by
  intro e he
  obtain ⟨l, hl, hP⟩ := exportsOf_spec ms e (hc e (by simp [Module.imports, he]))
  simp only [extExports, hl, Option.getD_some]
  exact ⟨trivial, hP⟩

/-- The initial `vis` are the exports of the EXTENDS modules. -/
theorem extends_vis (ms : List Module) (m : Module) (hc : Checked ms m) :
    ∀ n s, (n, s) ∈ ([] : Syms) ++ m.extends_.flatMap (extExports ms) ↔
      ∃ e ∈ m.extends_, Exported ms e n s := by
  intro n s
  simp only [List.nil_append, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, ((extExports_spec ms m hc e he).2 n s).1 h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, ((extExports_spec ms m hc e he).2 n s).2 h⟩

/-- The introduced symbols of the items of a checked module are computed. -/
theorem intros_some (ms : List Module) (m : Module) (hc : Checked ms m) :
    ∀ p ∈ sortKeyed (keyedItems m), (itemIntro ms m p.1).isSome := by
  intro p hp
  obtain ⟨k, i, it, h1, rfl⟩ := (sorted_facts m).2 p |>.1 hp
  obtain ⟨ns, hns, _⟩ := itemIntro_spec ms m hc h1
  simp [hns]

/-- Points are in existing items. -/
theorem itemOcc_some {ms : List Module} {m : Module} {k i : Nat} {Γ' : Ctx} {p : Point}
    (h : ItemOcc ms m k i Γ' p) : ∃ it, m.itemAt k i = some it := by
  unfold ItemOcc at h
  split at h
  all_goals first | exact ⟨_, by assumption⟩ | exact h.elim

/-- The specification is consistent: a module is well scoped iff it has no
violation. -/
theorem moduleWellScoped_iff (ms : List Module) (m : Module) :
    ModuleWellScoped ms m ↔ ∀ e, ¬ModViolation ms m e := by
  constructor
  · intro h e hv
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
    cases hv with
    | unknown _ hocc hr hn => exact hn (c1 _ _ _ _ _ hocc hr)
    | shadow hocc hd => exact c2 _ _ _ _ _ hocc hd
    | redef _ hr => exact c3 _ _ _ _ hr
    | instConflict hit he hd hb hne =>
      have := c4 _ _ _ _ _ _ hit he hd hb
      rcases hne with hne | hne
      · exact hne this.1
      · exact hne this.2
    | extConflict hext hpre he he' hne => exact hne (c5 _ _ _ _ _ _ _ hext hpre he he')
    | illegalSubst hit hio hp hn => exact hn ((c6 _ _ _ _ _ hit hio).1 _ hp)
    | dupSubst hit hio hs hm => exact (c6 _ _ _ _ _ hit hio).2.1 _ _ _ hs hm
    | missingSubst hit hio hd hn hnot => exact hnot ((c6 _ _ _ _ _ hit hio).2.2 _ _ hd hn)
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k i Γ' x r hocc hr
      obtain ⟨it, hit⟩ := itemOcc_some hocc
      exact Classical.byContradiction fun hn => h _ (.unknown hit hocc hr hn)
    · intro k i Γ' s d hocc hd
      exact h _ (.shadow hocc hd)
    · intro k i n d hr
      obtain ⟨it, _, hit, _⟩ := id hr
      exact h _ (.redef hit hr)
    · intro k i ins n s s' hit he hd hb
      exact Classical.byContradiction fun hn => h _ (.instConflict hit he hd hb (by
        by_cases h1 : s'.kind = s.kind
        · exact Or.inr fun h2 => hn ⟨h1, h2⟩
        · exact Or.inl h1))
    · intro pre e post e' n s s' hext hpre he he'
      exact Classical.byContradiction fun hn => h _ (.extConflict hext hpre he he' hn)
    · intro k i it M subs hit hio
      refine ⟨fun p hp => Classical.byContradiction fun hn => h _ (.illegalSubst hit hio hp hn),
        fun pre p post hs hm => h _ (.dupSubst hit hio hs hm),
        fun n s hd hn => Classical.byContradiction fun hnot =>
          h _ (.missingSubst hit hio hd hn hnot)⟩

/-- If the checker accepts a checked module, it is well scoped. -/
theorem checkModule_good (ms : List Module) (m : Module) (h : checkModule ms m = .ok ())
    (hc : Checked ms m) : ModuleWellScoped ms m := by
  obtain ⟨b, hb, hP⟩ := importsKnown_spec ms m
  have hb' : b = true := hP.2 hc
  subst hb'
  unfold checkModule at h
  rw [hb] at h
  simp only [bind_ok] at h
  obtain ⟨vis0, h1, h2⟩ := h
  have hex := extExports_spec ms m hc
  obtain ⟨rfl, hext⟩ := processExtends_ok ms m (extExports ms) m.extends_ [] vis0
    (fun e he => (hex e he).1) h1
  unfold sortedItems at h2
  have hitems := processItems_ok ms m _ _ (intros_some ms m hc) h2
  obtain ⟨_, hmem⟩ := sorted_facts m
  have hgood : ∀ k i it, m.itemAt k i = some it → ItemGood ms m k i := by
    intro k i it hit
    obtain ⟨pre, post, hL⟩ := List.append_of_mem ((hmem _).2 ⟨k, i, it, hit, rfl⟩)
    exact checkItem_good ms m hc k i it _ hit
      (vis_at ms m hc _ (extends_vis ms m hc) hL hit) (hitems pre _ post hL)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i Γ' x r hocc hr
    obtain ⟨it, hit⟩ := itemOcc_some hocc
    exact (hgood k i it hit).1 Γ' (.ref x) hocc r hr
  · intro k i Γ' s d hocc hd
    obtain ⟨it, hit⟩ := itemOcc_some hocc
    exact (hgood k i it hit).1 Γ' (.bind s) hocc d hd
  · intro k i n d hr
    obtain ⟨it, _, hit, _⟩ := id hr
    exact (hgood k i it hit).2.1 n d hr
  · intro k i ins n s s' hit
    exact (hgood k i _ hit).2.2.1 ins n s s' hit
  · intro pre e post e' n s s' hs he' he hs'
    have := checkExtConflicts_ok m e _ _ (hext pre e post hs) (n, s)
      (((hex e (by rw [hs]; simp)).2 n s).2 he) s' (by
        simp only [List.nil_append, List.mem_flatMap]
        exact ⟨e', he', ((hex e' (by rw [hs]; simp [he'])).2 n s').2 hs'⟩)
    exact this.symm
  · intro k i it M subs hit
    exact (hgood k i it hit).2.2.2 it M subs hit

/-- An error of `checkModule` is a violation of a checked module. -/
theorem checkModule_err (ms : List Module) (m : Module) (err : Error)
    (h : checkModule ms m = .error err) : Checked ms m ∧ ModViolation ms m err := by
  obtain ⟨b, hb, hP⟩ := importsKnown_spec ms m
  unfold checkModule at h
  rw [hb] at h
  cases b with
  | false => simp [pure_err'] at h
  | true =>
    have hc := hP.1 rfl
    refine ⟨hc, ?_⟩
    have hex := extExports_spec ms m hc
    simp only [bind_err] at h
    rcases h with h | ⟨vis0, h1, h⟩
    · obtain ⟨pre, e, post, hs, h⟩ := processExtends_err ms m (extExports ms) err m.extends_ []
        (fun e he => (hex e he).1) h
      obtain ⟨q, hq, s', hs', hne, rfl⟩ := checkExtConflicts_err m e _ err _ h
      simp only [List.nil_append, List.mem_flatMap] at hs'
      obtain ⟨e', he', hs''⟩ := hs'
      have heM : e ∈ m.extends_ := by rw [hs]; simp
      have he'M : e' ∈ m.extends_ := by rw [hs]; simp [he']
      exact .extConflict hs he' (((hex e heM).2 q.1 q.2).1 hq) (((hex e' he'M).2 _ _).1 hs'')
        (fun h' => hne h'.symm)
    · obtain ⟨rfl, _⟩ := processExtends_ok ms m (extExports ms) m.extends_ [] vis0
        (fun e he => (hex e he).1) h1
      unfold sortedItems at h
      obtain ⟨pre, p, post, hL, h⟩ :=
        processItems_err ms m err _ _ (intros_some ms m hc) h
      obtain ⟨_, hmem⟩ := sorted_facts m
      obtain ⟨k, i, it, hit, rfl⟩ := (hmem p).1 (by rw [hL]; simp)
      exact checkItem_bad ms m hc k i it _ hit
        (vis_at ms m hc _ (extends_vis ms m hc) hL hit) err h

/-- The checker accepts a module iff it is skipped or well scoped. -/
theorem checkModule_ok_iff (ms : List Module) (m : Module) :
    checkModule ms m = .ok () ↔ (Checked ms m → ModuleWellScoped ms m) := by
  constructor
  · exact checkModule_good ms m
  · intro h
    rcases except_cases (checkModule ms m) with ⟨⟨⟩, hok⟩ | ⟨err, herr⟩
    · exact hok
    · obtain ⟨hc, hv⟩ := checkModule_err ms m err herr
      exact absurd hv ((moduleWellScoped_iff ms m).1 (h hc) err)

/-- `checkModules` succeeds iff each module is accepted. -/
theorem checkModules_ok (ms : List Module) :
    ∀ l, checkModules ms l = .ok () ↔ ∀ m ∈ l, checkModule ms m = .ok ()
  | [] => by simp [checkModules, pure_ok']
  | m :: l => by
    simp only [checkModules, bind_ok_unit, checkModules_ok ms l, List.mem_cons, forall_eq_or_imp]

/-- An error of `checkModules` is an error of one module. -/
theorem checkModules_err (ms : List Module) (err : Error) :
    ∀ l, checkModules ms l = .error err → ∃ m ∈ l, checkModule ms m = .error err
  | [] => by simp [checkModules, pure_err']
  | m :: l => by
    simp only [checkModules, bind_err_unit]
    rintro (h | ⟨_, h⟩)
    · exact ⟨m, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h'⟩ := checkModules_err ms err l h
      exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩

end TlaFrontend.Scope

namespace TlaFrontend

open Scope

/-! ## The headline theorems -/

/-- Soundness and completeness: the checker accepts exactly the well-scoped
module lists. -/
theorem checkScopes_ok_iff (ms : List Module) : checkScopes ms = .ok () ↔ WellScoped ms := by
  unfold checkScopes WellScoped
  rw [checkModules_ok]
  exact forall_congr' fun m => forall_congr' fun _ => checkModule_ok_iff ms m

/-- Every reported error is genuine: it is justified by the specification
(`ModViolation`) in a checked module, with exactly the reported file,
location and message. -/
theorem checkScopes_error_violation (ms : List Module) (e : Error)
    (h : checkScopes ms = .error e) : Violation ms e := by
  obtain ⟨m, hm, h⟩ := checkModules_err ms e ms h
  obtain ⟨hc, hv⟩ := checkModule_err ms m e h
  exact ⟨m, hm, hc, hv⟩

/-- The specification is consistent: a list of modules is well scoped iff
the specification justifies no error. -/
theorem wellScoped_iff_no_violation (ms : List Module) :
    WellScoped ms ↔ ∀ e, ¬Violation ms e := by
  constructor
  · rintro h e ⟨m, hm, hc, hv⟩
    exact (moduleWellScoped_iff ms m).1 (h m hm hc) e hv
  · intro h m hm hc
    exact (moduleWellScoped_iff ms m).2 fun e hv => h e ⟨m, hm, hc, hv⟩

/-- A reported error means that the modules are not well scoped. -/
theorem checkScopes_error_not_wellScoped (ms : List Module) (e : Error)
    (h : checkScopes ms = .error e) : ¬WellScoped ms :=
  fun hw => (wellScoped_iff_no_violation ms).1 hw e (checkScopes_error_violation ms e h)

end TlaFrontend

/-! ## Examples (anti-vacuity) -/

namespace TlaFrontend.Scope.Examples

/-- An identifier node. -/
def ident (n : String) (l c : Nat) : Node := .leaf .ident n l c

/-- A number node. -/
def num (n : String) (l c : Nat) : Node := .leaf .number n l c

/-- An infix node at the position of its left operand (as the parser does). -/
def inf (op : String) (a b : Node) : Node := .mk .infix op [a, b] a.line a.column false []

/-- A bound `x \in S` at the position of `x`. -/
def bnd (x : String) (l c : Nat) (s : Node) : Node := .mk .bound "" [ident x l c, s] l c false []

/-- The set `{e}` at the given position. -/
def single (e : Node) (l c : Nat) : Node := .mk .setEnum "" [e] l c false []

/-- An operator definition `name == body` at line `l`, column 1. -/
def opDef (name : String) (body : Node) (l : Nat) : Definition :=
  .mk .operator name [] [] [body] false l 1 "" []

/-- A declaration at line `l`, column 10. -/
def decl (name : String) (l : Nat) : Declaration := { name := name, line := l, column := 10 }

/-- `EXTENDS Naturals  VARIABLE x  Op == x + 1  P == \E y \in {x} : y = Op`. -/
def okMod : Module :=
  { name := "Ok", file := "Ok.tla", line := 1, extends_ := ["Naturals"],
    variables := [{ name := "x", line := 3, column := 10 }],
    definitions := [opDef "Op" (inf "+" (ident "x" 4 7) (num "1" 4 11)) 4,
      opDef "P" (.mk .quant "\\E"
        [.mk .bound "" [ident "y" 5 9, .mk .setEnum "" [ident "x" 5 15] 5 14 false []] 5 9
          false [],
         inf "=" (ident "y" 5 19) (ident "Op" 5 23)] 5 6 false []) 5] }

/-- The checker accepts `okMod`. -/
theorem okMod_ok : checkScopes [okMod] = .ok () := by rfl

/-- Hence `okMod` is well scoped. -/
theorem okMod_wellScoped : WellScoped [okMod] := (checkScopes_ok_iff _).1 okMod_ok

/-- `Op == y`. -/
def unknownMod : Module :=
  { name := "U", file := "U.tla", line := 1, definitions := [opDef "Op" (ident "y" 2 7) 2] }

/-- "unknown identifier y". -/
theorem unknownMod_err :
    checkScopes [unknownMod] = .error (Error.mk "U.tla" 2 7 "unknown identifier y" 2) := by rfl

/-- `unknownMod` is not well scoped, directly from the specification: `y` is
not visible in the body of `Op`. -/
theorem unknownMod_not_wellScoped : ¬WellScoped [unknownMod] := by
  intro h
  have hocc : ItemOcc [unknownMod] unknownMod 2 0
      ((ItemCtx [unknownMod] unknownMod 2 0).ext (defBodySites (opDef "Op" (ident "y" 2 7) 2)))
      (.ref (ident "y" 2 7)) :=
    Occ.defBody (by decide) (by simp [opDef, Definition.body]) Occ.self
  have := (h unknownMod (by simp) (fun i hi => by simp [Module.imports, unknownMod] at hi)).1
    2 0 _ _ ("y", false) hocc (by simp [refs, ident, Node.leaf, Node.kind, Node.text, identHead])
  obtain ⟨d, hd⟩ := this
  unfold Ctx.ext ItemCtx ModBinding at hd
  rcases hd with (⟨h1, _⟩ | ⟨s, (⟨e, he, _⟩ | ⟨it, it', k', i', h1, h2, h3, h4⟩), _⟩) | ⟨s, hs, _⟩
  · exact absurd h1 (by decide)
  · simp [unknownMod] at he
  · match k', i', h2 with
    | 2, 0, h2 =>
      simp only [Module.itemAt, unknownMod] at h1 h2
      cases h1; cases h2
      exact keyLt_irrefl _ h3
    | 0, _, h2 | 1, _, h2 | 3, _, h2 | 4, _, h2 | 5, _, h2 =>
      simp [Module.itemAt, unknownMod] at h2
    | 2, _ + 1, h2 => simp [Module.itemAt, unknownMod] at h2
    | _ + 6, _, h2 => simp [Module.itemAt] at h2
  · simp [defBodySites, paramSites, fnSites, opDef, Definition.parameters, Definition.kind] at hs

/-- `A == B  B == 1`. -/
def laterMod : Module :=
  { name := "L", file := "L.tla", line := 1,
    definitions := [opDef "A" (ident "B" 2 6) 2, opDef "B" (num "1" 3 6) 3] }

/-- "defined or declared later". -/
theorem laterMod_err : checkScopes [laterMod] = .error (Error.mk "L.tla" 2 6
    "unknown identifier B (defined or declared later, in line 3)" 2) := by rfl

/-- `A == Ax  ASSUME Ax == TRUE`: the hint also for named assumptions. -/
def assumeLaterMod : Module :=
  { name := "AL", file := "AL.tla", line := 1,
    definitions := [opDef "A" (ident "Ax" 2 6) 2],
    assumptions := [{ name := "Ax", expr := ident "TRUE" 3 14, line := 3, column := 1 }] }

/-- "defined or declared later" for a named assumption. -/
theorem assumeLaterMod_err : checkScopes [assumeLaterMod] = .error (Error.mk "AL.tla" 2 6
    "unknown identifier Ax (defined or declared later, in line 3)" 2) := by rfl

/-- `Op == 1 + 2` without `EXTENDS Naturals`. -/
def notExtendedMod : Module :=
  { name := "N", file := "N.tla", line := 1,
    definitions := [opDef "Op" (inf "+" (num "1" 2 7) (num "2" 2 11)) 2] }

/-- "defined by the module Naturals, which is not extended". -/
theorem notExtendedMod_err : checkScopes [notExtendedMod] = .error (Error.mk "N.tla" 2 7
    "unknown operator + (defined by the module Naturals, which is not extended)" 2) := by rfl

/-- `Op == -1` with `EXTENDS Naturals` (prefix minus is in `Integers`). -/
def minusMod : Module :=
  { name := "Mi", file := "Mi.tla", line := 1, extends_ := ["Naturals"],
    definitions := [opDef "Op" (.mk .pre "-." [num "1" 2 8] 2 7 false []) 2] }

/-- "unknown operator -" for prefix minus. -/
theorem minusMod_err : checkScopes [minusMod] = .error (Error.mk "Mi.tla" 2 7
    "unknown operator - (defined by the module Integers, which is not extended)" 2) := by rfl

/-- `Op == {} \supseteq {}`: an operator that no module defines. -/
def unknownOpMod : Module :=
  { name := "O", file := "O.tla", line := 1,
    definitions := [opDef "Op" (inf "\\supseteq" (.mk .setEnum "" [] 2 7 false [])
      (.mk .setEnum "" [] 2 20 false [])) 2] }

/-- "unknown operator". -/
theorem unknownOpMod_err : checkScopes [unknownOpMod] = .error (Error.mk "O.tla" 2 7
    "unknown operator \\supseteq" 2) := by rfl

/-- `Op(n) == Op(n)`: an operator that is not RECURSIVE refers to itself. -/
def selfMod : Module :=
  { name := "Se", file := "Se.tla", line := 1,
    definitions := [.mk .operator "Op" ["n"] [] [.mk .ident "Op" [ident "n" 2 13] 2 10 false []]
      false 2 1 "" []] }

/-- "a definition that is not RECURSIVE cannot refer to itself". -/
theorem selfMod_err : checkScopes [selfMod] = .error (Error.mk "Se.tla" 2 10
    "unknown identifier Op (a definition that is not RECURSIVE cannot refer to itself)" 2) := by
  rfl

/-- The error is genuine. -/
theorem selfMod_violation : Violation [selfMod] (Error.mk "Se.tla" 2 10
    "unknown identifier Op (a definition that is not RECURSIVE cannot refer to itself)" 2) :=
  checkScopes_error_violation _ _ selfMod_err

/-- `EXTENDS Naturals  CONSTANT Nat`. -/
def redefMod : Module :=
  { name := "R", file := "R.tla", line := 1, extends_ := ["Naturals"],
    constants := [{ name := "Nat", line := 3, column := 10 }] }

/-- "multiple definitions" of a standard operator. -/
theorem redefMod_err : checkScopes [redefMod] = .error (Error.mk "R.tla" 3 10
    "multiple definitions of Nat (defined by the module Naturals)" 2) := by rfl

/-- `A == 1  A == 2`. -/
def dupDefMod : Module :=
  { name := "D", file := "D.tla", line := 1,
    definitions := [opDef "A" (num "1" 2 6) 2, opDef "A" (num "2" 3 6) 3] }

/-- "multiple definitions" of a name of the module itself. -/
theorem dupDefMod_err : checkScopes [dupDefMod] = .error (Error.mk "D.tla" 3 1
    "multiple definitions of A (defined in line 2)" 2) := by rfl

/-- The error is genuine. -/
theorem dupDefMod_violation : Violation [dupDefMod]
    (Error.mk "D.tla" 3 1 "multiple definitions of A (defined in line 2)" 2) :=
  checkScopes_error_violation _ _ dupDefMod_err

/-- `P`: `Pub == 1`. -/
def pMod : Module :=
  { name := "P", file := "P.tla", line := 1, definitions := [opDef "Pub" (num "1" 2 8) 2] }

/-- `EXTENDS P  Pub == 3`. -/
def userRedefMod : Module :=
  { name := "UR", file := "UR.tla", line := 1, extends_ := ["P"],
    definitions := [opDef "Pub" (num "3" 3 8) 3] }

/-- "multiple definitions" of a name of an extended user module. -/
theorem userRedefMod_err : checkScopes [userRedefMod, pMod] = .error (Error.mk "UR.tla" 3 1
    "multiple definitions of Pub (defined by the module P)" 2) := by rfl

/-- `CONSTANT X  VARIABLE X`: declarations of different kinds. -/
def declKindMod : Module :=
  { name := "DK", file := "DK.tla", line := 1, constants := [decl "X" 2],
    variables := [decl "X" 3] }

/-- "multiple definitions" of a declaration. -/
theorem declKindMod_err : checkScopes [declKindMod] = .error (Error.mk "DK.tla" 3 10
    "multiple definitions of X (declared in line 2)" 2) := by rfl

/-- `CONSTANT N, N`. -/
def declTwiceMod : Module :=
  { name := "DT", file := "DT.tla", line := 1,
    constants := [decl "N" 2, { name := "N", line := 2, column := 13 }] }

/-- Repeated declarations of one kind are accepted (SANY only warns). -/
theorem declTwiceMod_wellScoped : WellScoped [declTwiceMod] :=
  (checkScopes_ok_iff _).1 (by rfl)

/-- `VARIABLE x  A == \E x \in {1} : TRUE`. -/
def shadowMod : Module :=
  { name := "S", file := "S.tla", line := 1, variables := [decl "x" 2],
    definitions := [opDef "A" (.mk .quant "\\E"
      [bnd "x" 3 9 (single (num "1" 3 16) 3 15), ident "TRUE" 3 21] 3 6 false []) 3] }

/-- "multiple definitions" of a bound identifier. -/
theorem shadowMod_err : checkScopes [shadowMod] = .error (Error.mk "S.tla" 3 9
    "multiple definitions of x (declared in line 2)" 2) := by rfl

/-- `shadowMod` is not well scoped, directly from the specification: the
bound identifier `x` has the name of the visible VARIABLE `x`. -/
theorem shadowMod_not_wellScoped : ¬WellScoped [shadowMod] := by
  intro h
  have hocc : ItemOcc [shadowMod] shadowMod 2 0
      (((ItemCtx [shadowMod] shadowMod 2 0).ext []).ext [])
      (.bind ⟨"x", boundDesc 3, 3, 9⟩) :=
    Occ.defBody (o := .mk .quant "\\E" [bnd "x" 3 9 (single (num "1" 3 16) 3 15),
        ident "TRUE" 3 21] 3 6 false [])
      (by decide) (by simp [opDef, Definition.body])
      (Occ.binderBounds (bs := [bnd "x" 3 9 (single (num "1" 3 16) 3 15)])
        (body := [ident "TRUE" 3 21]) (by rfl)
        (Occ.boundSites (Occ.site (pre := []) (post := []) (by rfl))))
  have hc : Checked [shadowMod] shadowMod := fun i hi => by
    simp [Module.imports, shadowMod] at hi
  apply (h shadowMod (by simp) hc).2.1 2 0 _ _ (symDesc shadowMod (varSym shadowMod (decl "x" 2)))
    hocc
  refine Or.inl (Or.inl (Or.inr ⟨varSym shadowMod (decl "x" 2), Or.inr ?_, rfl⟩))
  exact ⟨.defn (shadowMod.definitions[0]'(by decide)), .var (decl "x" 2), 1, 0, rfl, rfl,
    Or.inl (by decide), rfl, rfl⟩

/-- `x == 1  F(x) == x`: a parameter has the name of a definition. -/
def paramMod : Module :=
  { name := "Pa", file := "Pa.tla", line := 1,
    definitions := [opDef "x" (num "1" 2 6) 2,
      .mk .operator "F" ["x"] [] [ident "x" 3 9] false 3 1 "" []] }

/-- "multiple definitions" of a parameter. -/
theorem paramMod_err : checkScopes [paramMod] = .error (Error.mk "Pa.tla" 3 1
    "multiple definitions of x (defined in line 2)" 2) := by rfl

/-- `A == \E x \in {1}, y \in {x} : TRUE`: the bounding sets are outside the
scope of the identifiers of the binder. -/
def depMod : Module :=
  { name := "Dep", file := "Dep.tla", line := 1,
    definitions := [opDef "A" (.mk .quant "\\E"
      [bnd "x" 2 9 (single (num "1" 2 15) 2 14), bnd "y" 2 19 (single (ident "x" 2 26) 2 25),
       ident "TRUE" 2 30] 2 6 false []) 2] }

/-- "unknown identifier x" in the second bounding set. -/
theorem depMod_err : checkScopes [depMod] = .error (Error.mk "Dep.tla" 2 26
    "unknown identifier x" 2) := by rfl

/-- `EXTENDS Naturals, Bags  Op == y`, with `Bags` not loaded. -/
def skipMod : Module :=
  { name := "S", file := "S.tla", line := 1, extends_ := ["Naturals", "Bags"],
    definitions := [opDef "Op" (ident "y" 2 7) 2] }

/-- A module that uses an unimplemented library module is not checked. -/
theorem skipMod_ok : checkScopes [skipMod] = .ok () := by rfl

/-- ... and it is not `Checked`, so `WellScoped` holds vacuously for it. -/
theorem skipMod_not_checked : ¬Checked [skipMod] skipMod := by
  intro h
  have := h "Bags" (by simp [Module.imports, skipMod])
  cases this with
  | std h => exact absurd h (by decide)
  | user _ h _ => simp [lookup, skipMod] at h

/-- `Base`: `LOCAL Hidden == 1  Pub == 2`. -/
def baseMod : Module :=
  { name := "Base", file := "Base.tla", line := 1,
    definitions := [.mk .operator "Hidden" [] [] [num "1" 2 17] true 2 7 "" [],
      opDef "Pub" (num "2" 3 8) 3] }

/-- `EXTENDS Base  A == Pub  B == Hidden`. -/
def rootMod : Module :=
  { name := "Root", file := "Root.tla", line := 1, extends_ := ["Base"],
    definitions := [opDef "A" (ident "Pub" 3 6) 3, opDef "B" (ident "Hidden" 4 6) 4] }

/-- LOCAL definitions are not exported. -/
theorem rootMod_err : checkScopes [rootMod, baseMod] = .error (Error.mk "Root.tla" 4 6
    "unknown identifier Hidden" 2) := by rfl

/-- The error is genuine. -/
theorem rootMod_violation : Violation [rootMod, baseMod]
    (Error.mk "Root.tla" 4 6 "unknown identifier Hidden" 2) :=
  checkScopes_error_violation _ _ rootMod_err

/-- `P == {y \in {y} : TRUE}`: the bounding set is outside the scope. -/
def boundSetMod : Module :=
  { name := "B", file := "B.tla", line := 1,
    definitions := [opDef "P" (.mk .setFilter ""
      [.mk .bound "" [ident "y" 2 8, .mk .setEnum "" [ident "y" 2 14] 2 13 false []] 2 8
        false [], ident "TRUE" 2 19] 2 7 false []) 2] }

/-- "unknown identifier y" in the bounding set. -/
theorem boundSetMod_err : checkScopes [boundSetMod] = .error (Error.mk "B.tla" 2 14
    "unknown identifier y" 2) := by rfl

/-- `A == InnerOp  INSTANCE Inner  B == InnerOp`, with `Inner` defining
`InnerOp`: an unnamed instance is visible from its position on. -/
def instMod : Module :=
  { name := "I", file := "I.tla", line := 1,
    definitions := [opDef "A" (ident "InnerOp" 2 6) 2, opDef "B" (ident "InnerOp" 4 6) 4],
    instances := [Instance.mk "Inner" false 3 1 []] }

/-- The instantiated module. -/
def innerMod : Module :=
  { name := "Inner", file := "Inner.tla", line := 1,
    definitions := [opDef "InnerOp" (num "1" 2 12) 2] }

/-- The use before the INSTANCE is reported. -/
theorem instMod_err : checkScopes [instMod, innerMod] = .error (Error.mk "I.tla" 2 6
    "unknown identifier InnerOp" 2) := by rfl

/-- Without the early use, the module is accepted. -/
theorem instMod_ok :
    WellScoped [{ instMod with definitions := [opDef "B" (ident "InnerOp" 4 6) 4] }, innerMod] :=
  (checkScopes_ok_iff _).1 (by rfl)

/-- `Inner2`: `VARIABLE iv  InnerOp == iv`. -/
def inner2Mod : Module :=
  { name := "Inner2", file := "Inner2.tla", line := 1, variables := [decl "iv" 2],
    definitions := [opDef "InnerOp" (ident "iv" 3 12) 3] }

/-- `INSTANCE Inner2` without a symbol `iv`. -/
def missingMod : Module :=
  { name := "Mi2", file := "Mi2.tla", line := 1, instances := [Instance.mk "Inner2" false 2 1 []] }

/-- "missing INSTANCE substitution". -/
theorem missingMod_err : checkScopes [missingMod, inner2Mod] = .error (Error.mk "Mi2.tla" 2 1
    "missing INSTANCE substitution for iv (declared by the module Inner2)" 2) := by rfl

/-- The error is genuine. -/
theorem missingMod_violation : Violation [missingMod, inner2Mod] (Error.mk "Mi2.tla" 2 1
    "missing INSTANCE substitution for iv (declared by the module Inner2)" 2) :=
  checkScopes_error_violation _ _ missingMod_err

/-- `VARIABLE iv  INSTANCE Inner2  A == InnerOp`. -/
def implicitMod : Module :=
  { name := "Im", file := "Im.tla", line := 1, variables := [decl "iv" 2],
    instances := [Instance.mk "Inner2" false 3 1 []],
    definitions := [opDef "A" (ident "InnerOp" 4 6) 4] }

/-- The implicit substitution by the visible `iv`: the instance makes
`InnerOp` visible. -/
theorem implicitMod_wellScoped : WellScoped [implicitMod, inner2Mod] :=
  (checkScopes_ok_iff _).1 (by rfl)

/-- `VARIABLE v  INSTANCE Inner2 WITH foo <- v`. -/
def illegalMod : Module :=
  { name := "Il", file := "Il.tla", line := 1, variables := [decl "v" 2],
    instances := [Instance.mk "Inner2" false 3 1 [("iv", ident "v" 3 27), ("foo", ident "v" 3 38)]] }

/-- "not a CONSTANT or VARIABLE". -/
theorem illegalMod_err : checkScopes [illegalMod, inner2Mod] = .error (Error.mk "Il.tla" 3 1
    "INSTANCE substitution for foo, which is not a CONSTANT or VARIABLE of the module Inner2" 2) := by
  rfl

/-- `VARIABLE v  I == INSTANCE Inner2 WITH iv <- v, iv <- v`. -/
def dupSubstMod : Module :=
  { name := "Du", file := "Du.tla", line := 1, variables := [decl "v" 2],
    namedInstances := [.mk .inst "I" [] [] [] false 3 1 "Inner2"
      [("iv", ident "v" 3 32), ("iv", ident "v" 3 41)]] }

/-- "multiple INSTANCE substitutions". -/
theorem dupSubstMod_err : checkScopes [dupSubstMod, inner2Mod] = .error (Error.mk "Du.tla" 3 1
    "multiple INSTANCE substitutions for iv" 2) := by rfl

/-- `CA`: `CONSTANT X`. -/
def caMod : Module := { name := "CA", file := "CA.tla", line := 1, constants := [decl "X" 2] }

/-- `DB`: `X == 1`. -/
def dbMod : Module :=
  { name := "DB", file := "DB.tla", line := 1, definitions := [opDef "X" (num "1" 2 6) 2] }

/-- `EXTENDS CA, DB`: a declaration and a definition of `X`. -/
def extConflictMod : Module :=
  { name := "EC", file := "EC.tla", line := 1, extends_ := ["CA", "DB"] }

/-- "multiple definitions ... by EXTENDS". -/
theorem extConflictMod_err : checkScopes [extConflictMod, caMod, dbMod] = .error
    (Error.mk "EC.tla" 1 1 "multiple definitions of X by EXTENDS DB (declared by the module CA)" 2) :=
  by rfl

/-- The error is genuine. -/
theorem extConflictMod_violation : Violation [extConflictMod, caMod, dbMod]
    (Error.mk "EC.tla" 1 1 "multiple definitions of X by EXTENDS DB (declared by the module CA)" 2) :=
  checkScopes_error_violation _ _ extConflictMod_err

/-- `CONSTANT X  INSTANCE DB`: the instance imports a definition `X`. -/
def instConflictMod : Module :=
  { name := "IC", file := "IC.tla", line := 1, constants := [decl "X" 2],
    instances := [Instance.mk "DB" false 3 1 []] }

/-- "multiple definitions ... by INSTANCE". -/
theorem instConflictMod_err : checkScopes [instConflictMod, dbMod] = .error
    (Error.mk "IC.tla" 3 1 "multiple definitions of X by INSTANCE DB (declared in line 2)" 2) :=
  by rfl

/-- `EXTENDS DL, DR  Y == XD`, where `DL` and `DR` extend `DD`, which
defines `XD`. -/
def diamondMods : List Module :=
  [{ name := "Di", file := "Di.tla", line := 1, extends_ := ["DL", "DR"],
     definitions := [opDef "Y" (ident "XD" 2 6) 2] },
   { name := "DL", file := "DL.tla", line := 1, extends_ := ["DD"] },
   { name := "DR", file := "DR.tla", line := 1, extends_ := ["DD"] },
   { name := "DD", file := "DD.tla", line := 1, definitions := [opDef "XD" (num "1" 2 7) 2] }]

/-- The same definition imported twice is accepted. -/
theorem diamond_wellScoped : WellScoped diamondMods :=
  (checkScopes_ok_iff _).1 (by rfl)

end TlaFrontend.Scope.Examples
