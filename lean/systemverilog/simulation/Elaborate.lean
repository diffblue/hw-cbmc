/-
  The design hierarchy for simulation (23.3, 23.10, 27.4–27.5).

  The type checker (`checkSourceEnv`) checks each design unit once, with
  default parameter values.  For simulation, every instance is elaborated
  again with `checkUnit` in *unroll* mode, with the parameter values of the
  instance: generate loops are unrolled into `genBlock`s with the genvar
  value as a `localparam`, conditional generate constructs are resolved, and
  every instance met is recorded in `Env.instances` together with its
  parameter values.  The result is a tree of instances, each with its own
  annotated `Module Ann`.

  A unit with instances is elaborated twice: the first pass yields the
  instances and their parameter values; the children are then elaborated,
  and the second pass types the port connections and the hierarchical
  references into the children against the children's actual
  parameterization (`Env.instUnits`).

  The instances that bind directives add to an instance (23.11) are in
  the tables of `checkSourceEnv` (`DefparamState.bindUnits`, `bindInsts`);
  `checkUnit` elaborates them at the end of the unit, so they are recorded
  in `Env.instances` like the instances written there.
-/
import elaboration.Items

namespace SV.Sim

open SV

/-- An instance in the design hierarchy. -/
structure InstNode where
  /-- hierarchical name, e.g. `top.u1.g[0].x` -/
  path     : String
  /-- the instance name relative to the parent, including generate block
  prefixes, e.g. `g[0].x` -/
  relPath  : String
  unit     : String
  params   : List (String × ParamVal)
  module   : Module Ann
  ports    : List PortSig
  /-- port connections, as given in the parent (empty for top units) -/
  conns    : List (PortConn Ann)
  children : List InstNode
  deriving Inhabited

/-- Instances among annotated items, with the generate block path of
each: `(relative name, unit, connections)`. -/
def collectInsts (pre : String) (is : List (Item Ann)) :
    List (String × String × List (PortConn Ann)) :=
  is.attach.flatMap fun ⟨it, _⟩ => match it with
    | .inst _ m _ insts => insts.map fun i => (pre ++ i.name, m, i.conns)
    | .genRegion is => collectInsts pre is
    | .genBlock (.mk (some n) is) => collectInsts (pre ++ n ++ ".") is
    | .genBlock (.mk none is) => collectInsts pre is
    | _ => []
termination_by is
decreasing_by all_goals (have := List.sizeOf_lt_of_mem ‹_›; simp at this ⊢; omega)

/-- The interface instances that an annotated connection of an array of
interface ports (25.4) names: the elements of an assignment pattern
(`Items.intfArrConns`), nested for several dimensions. -/
def intfLeaves (e : Expr Ann) : List (Expr Ann) :=
  match e with
  | .pattern _ items => items.attach.flatMap fun ⟨x, _⟩ => intfLeaves x
  | e => [e]
termination_by sizeOf e
decreasing_by (have := List.sizeOf_lt_of_mem ‹_›; simp at this ⊢; omega)

/-- Units that are not instantiated anywhere: the top-level units
(23.3.1), except those with a parameter without a default value that
`-P` does not give (6.20.2).  Interfaces and packages are never top units
here. -/
def topUnits (src : SourceText Pos) (env : Env) : List String :=
  let ms := src.filterMap fun | .module m => some m | _ => none
  let used := instantiatedUnits src
  (ms.filter fun m => m.kind != .interface && !used.contains m.name &&
    (missingParams m ((env.topParams.get? m.name).getD [])).isEmpty).map (·.name)

/-- Elaborate unit `m` in unroll mode with the given parameter values;
`path` is the hierarchical name of the instance, as a list. -/
def elabUnit (env : Env) (md : Module Pos) (vals : List (String × ParamVal))
    (instUnits : Std.HashMap String String) (path : List String) :
    Except String (Module Ann × List PortSig × Scope ×
      Array (String × String × List (String × ParamVal)) × List (String × Scope)) := do
  let env0 := { env with unroll := true, overrides := vals, instances := #[], instUnits,
                         newBlocks := [],
                         where_ := [], specDepth := 0, curClass := none, retTy := none,
                         procClock := none,
                         -- (the instances bound into the instance `path`, 23.11)
                         dp := { env.dp with inst := path, atInst := true, underBind := false } }
  match (checkUnit md).run env0 with
  | .ok ((ma, sigs, sc), env') => return (ma, sigs, sc, env'.instances, env'.newBlocks)
  | .error e => throw e

/-- Drop the first component (the unit name) of a path recorded by the
elaborator. -/
def dropFirst (p : String) : String :=
  match p.splitOn "." with
  | _ :: rest => String.intercalate "." rest
  | [] => p

/-- Recursively elaborate an instance of unit `unit`.  Returns the node
and the scope of the unit's body. -/
def elabInstF (fuel : Nat) (env : Env) (depth : Nat) (path relPath unit : String)
    (vals : List (String × ParamVal)) :
    Except String (InstNode × Scope × List (String × Scope) × Std.HashMap String UnitInfo) := do
  if depth > 64 then throw s!"{path}: instantiation is nested too deeply (recursive instantiation?)"
  -- `fuel = 65 - depth`
  let fuel + 1 := fuel | throw s!"{path}: instantiation is nested too deeply (recursive instantiation?)"
  let some md := env.unitDecls.get? unit | throw s!"{path}: unknown unit '{unit}'"
  -- the values of the defparams that target the instance (23.10.1,
  -- `checkSourceEnv`)
  let vals := if env.dp.active then dpMerge md vals ((env.dp.vals.get? path).getD []) else vals
  let pathL := path.splitOn "."
  let (ma, sigs, sc, insts, bs) ← elabUnit env md vals {} pathL
  if insts.isEmpty then
    return ({ path, relPath, unit, params := vals, module := ma, ports := sigs, conns := [],
              children := [] }, sc, bs, {})
  -- the children, by the name recorded by the elaborator
  let mut kids : Array InstNode := #[]
  let mut env' := env
  let mut iu : Std.HashMap String String := {}
  let mut newUnits : Std.HashMap String UnitInfo := {}
  -- the block scopes added by the children, the latest first
  let mut kidBlocks : List (String × Scope) := []
  for (p, u, vs) in insts do
    let rel := dropFirst p
    let (k, ksc, kbs, kus) ← elabInstF fuel env (depth + 1) (path ++ "." ++ rel) rel u vs
    kids := kids.push k
    -- the generate blocks and instances of the child, for hierarchical
    -- references: only the blocks added by the child (`kbs`, the latest
    -- first, so the latest is inserted last)
    env' := { env' with blockScopes := kbs.foldr (fun (k, v) m => m.insert k v) env'.blockScopes,
                        units := kus.fold (fun m k v => m.insert k v) env'.units }
    kidBlocks := kbs ++ kidBlocks
    newUnits := kus.fold (fun m k v => m.insert k v) newUnits
    -- the child's own parameterization, for the second pass
    let key := s!"{u}@{path}.{rel}"
    let info : UnitInfo := match env.units.get? u with
      | some ui => { ui with ports := some k.ports, scope := some ksc }
      | none => { kind := md.kind, nparams := none, ports := some k.ports, scope := some ksc }
    env' := { env' with units := env'.units.insert key info }
    newUnits := newUnits.insert key info
    iu := iu.insert p key
  let (ma, sigs, sc, _, bs) ← elabUnit env' md vals iu pathL
  let bs := bs ++ kidBlocks
  -- the first instance of each name, as `find?` would
  let found : Std.HashMap String (List (PortConn Ann)) :=
    (collectInsts "" ma.items).foldl (fun m (n, _, cs) => m.insertIfNew n cs) {}
  let children := kids.toList.map fun k =>
    match found.get? k.relPath with
    | some cs => { k with conns := cs }
    | none => k
  return ({ path, relPath, unit, params := vals, module := ma, ports := sigs, conns := [],
            children }, sc, bs, newUnits)

/-- Recursively elaborate an instance of unit `unit`, at most 64 levels
deep.  Returns the node and the scope of the unit's body. -/
def elabInst (env : Env) (depth : Nat) (path relPath unit : String)
    (vals : List (String × ParamVal)) :
    Except String (InstNode × Scope × List (String × Scope) × Std.HashMap String UnitInfo) :=
  elabInstF (65 - depth) env depth path relPath unit vals

/-- Build the design hierarchy: one tree per top unit (or the given
top unit). -/
def elaborate (src : SourceText Pos) (env : Env) (top : Option String) :
    Except String (List InstNode) := do
  let tops ← match top with
    | some t =>
      if (env.unitDecls.get? t).isNone then throw s!"top unit '{t}' not found"
      pure [t]
    | none => pure (topUnits src env)
  -- a compilation unit without modules is legal (3.12), although a design
  -- has at least one top-level module (23.3.1).  svsim accepts it, and runs
  -- the initializers only.  Only an explicit `--top` must name an existing unit, and
  -- modules that cannot be top units (missing parameter values) are an error.
  if tops.isEmpty && top.isNone &&
      src.any (fun | .module m => m.kind != .interface | _ => false) then
    throw "no top-level module"
  tops.mapM fun t => do return (← elabInst env 0 t t t ((env.topParams.get? t).getD [])).1

end SV.Sim
