/-
  Rewrites of the parse tree before type checking:

  * `defparam` (23.10.1): the value of `defparam i.P = v;` becomes the
    parameter value assignment `.P(v)` of the instance `i` (23.10.2), so
    that the instance is elaborated with it like any other override.  The
    target must be a parameter of an instance in the same scope (the
    module or generate block of the `defparam`); other hierarchical
    targets are resolved during the elaboration of the design
    (`Items.resolveDefparams`), and with such targets, every instance
    gets an item of its own (`splitInsts`), as with bind directives
    (23.11) that are resolved during the elaboration of the design
    (`needsHier`).  A `defparam` takes
    precedence over a parameter value assignment of the instance
    (23.10.3), and the last `defparam` of a parameter wins (23.10.1).
  * instances of user-defined primitives (29.3) parsed as module instances
    (`u i (a, b, c);`, when the parser had not seen the primitive yet)
    become `Item.udpInst`.
-/
import parser.Syntax
import parser.Show
import Std.Data.HashMap

namespace SV.Rewrite

/-- The termination proofs of the recursion over the items of a scope:
the items of a generate construct among `is` are smaller than `is`. -/
macro "item_decr" : tactic =>
  `(tactic| (simp_wf
             try have := List.sizeOf_lt_of_mem ‹Item.genRegion _ ∈ _›
             try have := List.sizeOf_lt_of_mem ‹Item.genBlock _ ∈ _›
             try have := List.sizeOf_lt_of_mem ‹Item.genFor _ _ _ _ _ _ ∈ _›
             try have := List.sizeOf_lt_of_mem ‹Item.genIf _ _ _ ∈ _›
             try have := List.sizeOf_lt_of_mem ‹Item.genCase _ _ ∈ _›
             try have := List.sizeOf_lt_of_mem ‹GenCaseItem.mk _ _ ∈ _›
             subst_vars
             first
             | exact List.sizeOf_lt_of_mem (by assumption)
             | ((try simp at *) <;> omega)))

/-- The parameters of a unit that an instance can override, in order, and
whether each is a type parameter (23.2.3, 23.10). -/
def overridableNames (m : Module Pos) : List (String × Bool) :=
  let ds := if !m.params.isEmpty then m.params else
    m.items.filterMap fun | .decl d@(.param false ..) | .decl d@(.typeParam false ..) => some d | _ => none
  ds.flatMap fun
    | .param false _ xs => xs.map (·.name, false)
    | .typeParam false n _ _ => [(n, true)]
    | _ => []

/-- All parameter names of a unit (also local ones), with whether they are
type parameters. -/
def allParamNames (m : Module Pos) : List (String × Bool × Bool) :=
  -- with a parameter port list, the parameters of the body are local
  -- parameters (6.20.1)
  let hasPorts := !m.params.isEmpty
  let names (body : Bool) (ds : List (Decl Pos)) : List (String × Bool × Bool) :=
    ds.flatMap fun
      | .param l _ xs => xs.map (·.name, false, l || (body && hasPorts))
      | .typeParam l n _ _ => [(n, true, l || (body && hasPorts))]
      | _ => []
  names false m.params ++ names true (m.items.filterMap fun | .decl d => some d | _ => none)

/-- The instances of a scope: its items and those of its generate regions
(which are not scopes of their own). -/
def scopeInsts (is : List (Item Pos)) : List (String × String × Option (List (Dim Pos))) :=
  is.attach.flatMap fun
    | ⟨.inst _ m _ insts, _⟩ => insts.map fun i => (i.name, m, some i.udims)
    | ⟨.genRegion is, _⟩ => scopeInsts is
    | _ => []
termination_by is
decreasing_by all_goals item_decr

/-- The `defparam` assignments of a scope, in order. -/
def scopeDefparams (is : List (Item Pos)) : List (Pos × Expr Pos × Expr Pos) :=
  is.attach.flatMap fun
    | ⟨.defparam p as, _⟩ => as.map fun (l, r) => (p, l, r)
    | ⟨.genRegion is, _⟩ => scopeDefparams is
    | _ => []
termination_by is
decreasing_by all_goals item_decr

/-- The parameter value assignments `ps` of an instance of `m` with the
values `vs` set by name (a value replaces an assignment of the same
parameter; ordered assignments become named ones). -/
def withValues (m : Option (Module Pos)) (ps : List (ParamConn Pos))
    (vs : List (String × Expr Pos)) : List (ParamConn Pos) :=
  let names := (m.map overridableNames).getD []
  let named := ps.zipIdx.map fun (c, i) =>
    match c with
    | .ordered e => (names[i]?.map (·.1)).elim c fun n => .named n (some e)
    | .orderedType t => (names[i]?.map (·.1)).elim c fun n => .namedType n t
    | _ => c
  let connName : ParamConn Pos → Option String
    | .named n _ | .namedType n _ => some n
    | _ => none
  let kept := named.filter fun c => !(connName c |>.any fun n => vs.any (·.1 == n))
  kept ++ vs.map fun (n, e) => .named n (some e)

/-- An instance of a user-defined primitive (29.3, A.5.4) as a `udpInst`
item. -/
def udpInstItem (p : Pos) (m : String) (ps : List (ParamConn Pos)) (insts : List (Instance Pos)) :
    Except String (List (Item Pos)) := do
  let delays ← ps.mapM fun
    | .ordered e => pure e
    | _ => throw s!"{p}: type error: an instance of UDP '{m}' takes delays, not parameter values (A.5.4)"
  let gis ← insts.mapM fun i => do
    let range ← match i.udims with
      | [] => pure none
      | [.range a b] => pure (some (a, b))
      | _ => throw s!"{p}: type error: invalid range of an array of instances of UDP '{m}' (28.3.5)"
    let terms ← i.conns.mapM fun
      | .ordered (some e) => pure e
      | .ordered none => throw s!"{p}: type error: an empty terminal of an instance of UDP '{m}' (A.5.4)"
      | _ => throw s!"{p}: type error: the terminals of a UDP instance are connected by position (A.5.4)"
    pure { pos := p, name := some i.name, range, terms : GateInst Pos }
  return [.udpInst p m {} delays gis]

mutual
/-- Rewrite the items of one scope. -/
def scope (mods : Std.HashMap String (Module Pos)) (udps : List String)
    (is : List (Item Pos)) : Except String (List (Item Pos)) := do
  let insts := scopeInsts is
  -- the values set by the defparams, by instance
  let mut vals : List (String × List (String × Expr Pos)) := []
  for (p, l, r) in scopeDefparams is do
    let err (m : String) : Except String Unit :=
      throw s!"{p}: type error: defparam '{Show.expr l}': {m}"
    match l with
    | .member _ (.ident _ none i) n =>
      match insts.find? (·.1 == i) with
      | none =>
        -- another target: resolved during the elaboration of the design
        -- (`isLocal`, `Items.resolveDefparams`)
        pure ()
      | some (_, m, ud) =>
        if ud.any (!·.isEmpty) then
          err s!"'{i}' is an array of instances (23.10.1)"
        if let some md := mods.get? m then
          match (allParamNames md).find? (·.1 == n) with
          | none => err s!"'{m}' has no parameter '{n}' (23.10.1)"
          | some (_, true, _) => err s!"'{n}' is a type parameter of '{m}', which a defparam cannot set (6.20.3)"
          | some (_, false, true) =>
            err s!"'{n}' is a local parameter of '{m}', which a defparam cannot set (6.20.4)"
          | some _ => pure ()
        -- the last defparam of a parameter wins (23.10.1)
        let old := (vals.lookup i).getD []
        let new := old.filter (fun (x : String × Expr Pos) => x.1 != n) ++ [(n, r)]
        vals := (i, new) :: vals.filter (·.1 != i)
    | _ => pure ()
  let vals' := vals
  is.attach.flatMapM fun ⟨it, h⟩ => do
    match it, h with
    | .inst p m ps insts, _ =>
      if udps.contains m && !mods.contains m then
        -- an instance of a user-defined primitive (29.3, A.5.4)
        return ← udpInstItem p m ps insts
      if insts.all (fun i => (vals'.lookup i.name).isNone) then return [it]
      -- instances with defparams get their own item
      let md := mods.get? m
      return insts.map fun i =>
        match vals'.lookup i.name with
        | some vs => .inst p m (withValues md ps vs) [i]
        | none => .inst p m ps [i]
    | .genRegion is', _ =>
      -- a generate region is not a scope (27.3)
      return [.genRegion (← region mods udps vals' is')]
    | it, _ => return [← nested mods udps it]
termination_by sizeOf is
decreasing_by all_goals item_decr

/-- The items of a generate region in a scope with the defparam values
`vals` of that scope. -/
def region (mods : Std.HashMap String (Module Pos)) (udps : List String)
    (vals : List (String × List (String × Expr Pos))) (is : List (Item Pos)) :
    Except String (List (Item Pos)) :=
  is.attach.flatMapM fun ⟨it, h⟩ => do
    match it, h with
    | .inst p m ps insts, _ =>
      if udps.contains m && !mods.contains m then
        return ← udpInstItem p m ps insts
      if insts.all (fun i => (vals.lookup i.name).isNone) then return [it]
      let md := mods.get? m
      return insts.map fun i =>
        match vals.lookup i.name with
        | some vs => .inst p m (withValues md ps vs) [i]
        | none => .inst p m ps [i]
    | .genRegion is', _ => return [.genRegion (← region mods udps vals is')]
    | it, _ => return [← nested mods udps it]
termination_by sizeOf is
decreasing_by all_goals item_decr

/-- The generate blocks of an item are scopes of their own (27.5). -/
def nested (mods : Std.HashMap String (Module Pos)) (udps : List String)
    (it : Item Pos) : Except String (Item Pos) := do
  match it with
  | .genBlock (.mk n is) => return .genBlock (.mk n (← scope mods udps is))
  | .genFor d v i c s (.mk n is) => return .genFor d v i c s (.mk n (← scope mods udps is))
  | .genIf c (.mk n is) e =>
    let t' := GenBlock.mk n (← scope mods udps is)
    let e' ← match e with
      | some (.mk n' is') => pure (some (GenBlock.mk n' (← scope mods udps is')))
      | none => pure none
    return .genIf c t' e'
  | .genCase e items =>
    return .genCase e (← items.attach.mapM fun ⟨x, h⟩ => match x, h with
      | .mk ls (.mk n is), _ => do return .mk ls (.mk n (← scope mods udps is)))
  | _ => return it
termination_by sizeOf it
decreasing_by all_goals item_decr
end

/-- Is the target of a defparam `l` an instance in the scope of the
defparam (`insts`), so that `scope` resolves it? -/
def isLocal (insts : List (String × String × Option (List (Dim Pos)))) (l : Expr Pos) : Bool :=
  match l with
  | .member _ (.ident _ none i) _ => insts.any (·.1 == i)
  | _ => false

/-- Are there defparams in the items of a scope (not in its generate
blocks) whose targets are not instances of their scope? -/
def localHier (is : List (Item Pos)) : Bool :=
  let insts := scopeInsts is
  (scopeDefparams is).any (fun (_, l, _) => !isLocal insts l)

/-- `hasHierDefparam` for the generate blocks among `is`. -/
def nestedHier (is : List (Item Pos)) : Bool :=
  is.attach.any fun
    | ⟨.genRegion is, _⟩ => nestedHier is
    | ⟨.genBlock (.mk _ is), _⟩ | ⟨.genFor _ _ _ _ _ (.mk _ is), _⟩ => localHier is || nestedHier is
    | ⟨.genIf _ (.mk _ t) e, _⟩ =>
      (localHier t || nestedHier t) ||
        (e.attach.any fun | ⟨.mk _ is, _⟩ => localHier is || nestedHier is)
    | ⟨.genCase _ items, _⟩ =>
      items.attach.any fun | ⟨.mk _ (.mk _ is), _⟩ => localHier is || nestedHier is
    | _ => false
termination_by is
decreasing_by all_goals item_decr

/-- Are there defparams in the items of a scope (and its generate blocks)
whose targets are not instances of their scope?  These are resolved
during the elaboration of the design (23.10.1, 23.10.4.1). -/
def hasHierDefparam (is : List (Item Pos)) : Bool :=
  localHier is || nestedHier is

/-- One item per instance: `M a(), b();` becomes `M a(); M b();`, so
that each instance can refer to a specialization of its own (with the
values of the defparams that target it). -/
def splitInsts (is : List (Item Pos)) : List (Item Pos) :=
  is.attach.flatMap fun
    | ⟨.inst p m ps insts, _⟩ =>
      if insts.length ≥ 2 then insts.map fun i => .inst p m ps [i] else [.inst p m ps insts]
    | ⟨.genRegion is, _⟩ => [.genRegion (splitInsts is)]
    | ⟨.genBlock (.mk n is), _⟩ => [.genBlock (.mk n (splitInsts is))]
    | ⟨.genFor d v i c s (.mk n is), _⟩ => [.genFor d v i c s (.mk n (splitInsts is))]
    | ⟨.genIf c (.mk n t) e, _⟩ =>
      [.genIf c (.mk n (splitInsts t)) (e.attach.map fun | ⟨.mk n' is, _⟩ => .mk n' (splitInsts is))]
    | ⟨.genCase e items, _⟩ =>
      [.genCase e (items.attach.map fun | ⟨.mk ls (.mk n is), _⟩ => .mk ls (.mk n (splitInsts is)))]
    | x => [x.1]
termination_by is
decreasing_by all_goals item_decr

/-- Are there bind directives (23.11) among the items of a unit, also in
its generate blocks?  Their targets are resolved during the elaboration
of the design (`Items.resolveBinds`), like the targets of defparams. -/
def hasBind (is : List (Item Pos)) : Bool :=
  is.attach.any fun
    | ⟨.bind .., _⟩ => true
    | ⟨.genRegion is, _⟩ | ⟨.genBlock (.mk _ is), _⟩ | ⟨.genFor _ _ _ _ _ (.mk _ is), _⟩ =>
      hasBind is
    | ⟨.genIf _ (.mk _ t) e, _⟩ => hasBind t || (e.attach.any fun | ⟨.mk _ is, _⟩ => hasBind is)
    | ⟨.genCase _ items, _⟩ => items.attach.any fun | ⟨.mk _ (.mk _ is), _⟩ => hasBind is
    | _ => false
termination_by is
decreasing_by all_goals item_decr

/-- Does a bind directive of the compilation unit have target instances?
(One without them binds into all instances of its target scope, which
needs no elaboration of the design.) -/
def bindNeedsDesign : Item Pos → Bool
  | .bind _ t ts .. => ts.isSome || !(t matches .ident _ none _)
  | _ => false

/-- Does the source text have defparams whose targets `scope` does not
resolve, or bind directives (23.11) that are resolved during the
elaboration of the design? -/
def needsHier (src : SourceText Pos) : Bool :=
  src.any fun
    | .module m => hasHierDefparam m.items || hasBind m.items
    | .item i => bindNeedsDesign i
    | _ => false

def hasDefparam (is : List (Item Pos)) : Bool :=
  is.attach.any fun
    | ⟨.defparam .., _⟩ => true
    | ⟨.genRegion is, _⟩ | ⟨.genBlock (.mk _ is), _⟩ | ⟨.genFor _ _ _ _ _ (.mk _ is), _⟩ =>
      hasDefparam is
    | ⟨.genIf _ (.mk _ t) e, _⟩ => hasDefparam t || (e.attach.any fun | ⟨.mk _ is, _⟩ => hasDefparam is)
    | ⟨.genCase _ items, _⟩ => items.attach.any fun | ⟨.mk _ (.mk _ is), _⟩ => hasDefparam is
    | _ => false
termination_by is
decreasing_by all_goals item_decr

/-- Apply the rewrites to a source text. -/
def source (src : SourceText Pos) : Except String (SourceText Pos) := do
  let mods : Std.HashMap String (Module Pos) := src.foldl (fun m d => match d with
    | .module x => m.insert x.name x
    | _ => m) {}
  let udps := src.filterMap fun | .item (.udp u) => some u.name | _ => none
  let hier := needsHier src
  let hasWork := !udps.isEmpty || hier || src.any fun
    | .module m => hasDefparam m.items
    | _ => false
  if !hasWork then return src
  src.mapM fun
    | .module m => do
      let is ← scope mods udps m.items
      return .module { m with items := if hier then splitInsts is else is }
    | d => pure d

end SV.Rewrite
