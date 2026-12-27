import TlaFrontend.Spec.Scope

/-!
# The scope check of the TLA+ front-end

An executable model of `tla_check_scopes` in `src/tlalang/tla_scope.cpp`
(branch of diffblue/hw-cbmc#2659).  The C++ keeps the visible module-level
symbols in `visible` (in the order in which they became visible, a name may
occur several times) and the bound identifiers, parameters and LET
definitions of the enclosing binders in the stack `bound`, each with a
description; it visits the items of each module in source order and throws
the first error.  Here `vis` is the list of visible module-level symbols and
`bnd` the list of bound names with their descriptions, outermost first, and
the traversal is the same, in the same order:

    void check(const tla_modulet &module)
    {
      if(!imports_known(module))
        return;
      ...
      for(const auto &e : module.extends) { ... conflicts ...; visible.add }
      // the items of the module in the order in which they appear
      ... std::stable_sort(items ...) by line, column
      for(const auto &item : items)
        switch(item.kind) { case 0: declare(constant) ... }
    }

The tables (standard modules, core operators) and the error messages are
those of `TlaFrontend.Spec.Scope`.

Deviation: on an import cycle the C++ recurses forever in `imports_known`
(and `exports`); here a module on a cycle is not implemented, so the modules
that use it are skipped.  The fuel of `knownAux` and `exportsAux` never runs
out (`TlaFrontend.Proof.Scope`); if it did, the result would be an internal
error, never a silent answer.
-/

namespace TlaFrontend.Scope

/-! ## Imports and exports -/

/-- Conjunction of `f` over a list, stopping at the first `false` or failure
(the loop of `imports_known`). -/
def knownList (f : String → Option Bool) : List String → Option Bool
  | [] => some true
  | x :: xs =>
    match f x with
    | some true => knownList f xs
    | r => r

/-- `imports_known` for the module called `M`: `avail` are the loaded modules
not yet on the current path (a module on the path is on a cycle), `fuel`
bounds the depth; `none` if the fuel runs out. -/
def knownAux (ms : List Module) : Nat → List String → String → Option Bool
  | 0, _, _ => none
  | fuel + 1, avail, M =>
    if isStdModule M then some true
    else
      match lookup ms M with
      | none => some false
      | some m =>
        if avail.contains M then knownList (knownAux ms fuel (avail.erase M)) m.imports
        else some false

/-- `imports_known(module)`: whether all imports of `m` are usable. -/
def importsKnown (ms : List Module) (m : Module) : Option Bool :=
  knownList (knownAux ms (ms.length + 1) (ms.map (·.name))) m.imports

/-- A list of visible symbols. -/
abbrev Syms := List (String × Sym)

/-- Concatenation of `f` over a list; `none` if one of them fails. -/
def collect (f : String → Option Syms) : List String → Option Syms
  | [] => some []
  | x :: xs =>
    match f x, collect f xs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- The first occurrence of each entry, in order (the loop at the end of
`exports`). -/
def dedup : Syms → Syms
  | [] => []
  | x :: xs => x :: (dedup xs).filter (fun y => decide (y ≠ x))

/-- The definitions among the symbols, which INSTANCE imports. -/
def instPart (l : Syms) : Syms :=
  l.filter (fun q => !q.2.kind.isDecl)

/-- The symbols that a user module exports by itself:

    for(const auto &c : m.constants) all.emplace_back(c.name, CONSTANT ...);
    for(const auto &v : m.variables) all.emplace_back(v.name, VARIABLE ...);
    for(const auto &d : m.definitions) if(!d.is_local) all.emplace_back(...);
    for(const auto &d : m.named_instances) if(!d.is_local) all.emplace_back(...);
    for(const auto &a : m.assumptions) if(!a.name.empty()) all.emplace_back(...);
-/
def ownExports (m : Module) : Syms :=
  m.constants.map (fun c => (c.name, constSym m c)) ++
  m.variables.map (fun v => (v.name, varSym m v)) ++
  (m.definitions.filter (!·.isLocal)).map (fun d => (d.name, defSym m d)) ++
  (m.namedInstances.filter (!·.isLocal)).map (fun d => (d.name, namedSym m d)) ++
  (m.assumptions.filter (·.name != "")).map (fun a => (a.name, assumeSym m a))

/-- `exports(name)`: the symbols that EXTENDS of `M` makes visible (those of
its EXTENDS modules, the definitions of its non-LOCAL instances, and its own
symbols, without repetitions); `avail` and `fuel` as for `knownAux`. -/
def exportsAux (ms : List Module) : Nat → List String → String → Option Syms
  | 0, _, _ => none
  | fuel + 1, avail, M =>
    if isStdModule M then some ((stdExports M).map (fun n => (n, stdSym n)))
    else
      match lookup ms M with
      | none => some []
      | some m =>
        if avail.contains M then
          let f := exportsAux ms fuel (avail.erase M)
          match collect f m.extends_,
              collect f ((m.instances.filter (!·.isLocal)).map (·.module)) with
          | some a, some b => some (dedup (a ++ instPart b ++ ownExports m))
          | _, _ => none
        else none

/-- `exports(M)` with the initial fuel. -/
def exportsOf (ms : List Module) (M : String) : Option Syms :=
  exportsAux ms (ms.length + 1) (ms.map (·.name)) M

/-! ## Expressions -/

/-- `is_visible`: a core name, a visible module-level name, or a bound
name. -/
def isVisible (vis : Syms) (bnd : List (String × String)) (n : String) : Bool :=
  isCoreName n || vis.any (·.1 == n) || bnd.any (·.1 == n)

/-- The description of the first binding of `n` (`check_site`): a core
name, the first visible module-level symbol, or the outermost bound name. -/
def conflictDesc (m : Module) (vis : Syms) (bnd : List (String × String)) (n : String) :
    Option String :=
  if isCoreName n then some builtinDesc
  else
    match vis.find? (·.1 == n) with
    | some p => some (symDesc m p.2)
    | none => (bnd.find? (·.1 == n)).map (·.2)

/-- A site as an entry of `bound`. -/
def Site.pair (s : Site) : String × String := (s.name, s.desc)

/-- `check_site` for each site, each of which sees the earlier ones:

    if(is_core_name(name)) other = "a built-in operator";
    else if(auto s = visible.find(name)) other = describe(*s);
    else { for(const auto &b : bound) if(b.first == name) ...;
           if(other.empty()) { bound.emplace_back(name, description); return; } }
    error(line, column, "multiple definitions of " + name + " (" + other + ")");
-/
def checkSites (m : Module) (vis : Syms) :
    List (String × String) → List Site → Except Error Unit
  | _, [] => pure ()
  | bnd, s :: ss =>
    match conflictDesc m vis bnd s.name with
    | some d => throw (shadowError m s d)
    | none => checkSites m vis (bnd ++ [s.pair]) ss

/-- The check of the names that node `x` refers to by itself:

    case kindt::IDENT: ... if(!is_visible(prefix)) unknown(...prefix);
    case kindt::INFIX: if(!is_core_infix(node.text)) check_operator(node);
    case kindt::PREFIX: if(!is_core_prefix(node.text)) check_operator(node);
    case kindt::POSTFIX: if(node.text != "'") check_operator(node);
-/
def checkRefs (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String))
    (x : Node) : List (String × Bool) → Except Error Unit
  | [] => pure ()
  | r :: rs =>
    if isVisible vis bnd r.1 then checkRefs m sf vis bnd x rs
    else throw (unknownError m sf x r)

/-- The entries of `bound` for a list of sites. -/
def pairs (ss : List Site) : List (String × String) := ss.map Site.pair

mutual
/-- `check_expr`; `sf` is the operator being defined (`self_name`). -/
def checkExpr (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String)) :
    Node → Except Error Unit
  -- bound, body
  | .mk .setFilter _ ops _ _ _ _ => checkBinder1 m sf vis bnd ops
  | .mk .choose _ ops _ _ _ _ => checkBinder1 m sf vis bnd ops
  -- e, bounds...
  | .mk .setMap _ ops _ _ _ _ => checkBinderMap m sf vis bnd ops
  | .mk .funConstr _ ops _ _ _ _ => checkBinderMap m sf vis bnd ops
  -- bounds..., body
  | .mk .quant _ ops _ _ _ _ => do
    checkQuantSets m sf vis bnd ops
    checkSites m vis bnd (boundsSites (splitLast ops).1)
    checkLast m sf vis (bnd ++ pairs (boundsSites (splitLast ops).1)) ops
  | .mk .letIn _ ops _ _ _ defs => do
    checkLetDefs m sf vis bnd defs
    checkExprs m sf vis (bnd ++ pairs (letSites defs)) ops
  | .mk k t ops l c p defs => do
    checkRefs m sf vis bnd (.mk k t ops l c p defs) (refs (.mk k t ops l c p defs))
    checkExprs m sf vis bnd ops

/-- `check_expr` on each element. -/
def checkExprs (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String)) :
    List Node → Except Error Unit
  | [] => pure ()
  | x :: xs => do
    checkExpr m sf vis bnd x
    checkExprs m sf vis bnd xs

/-- SET_FILTER and CHOOSE: the bounding set of `operands[0]`, its pattern,
then the other operands in its scope. -/
def checkBinder1 (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String)) :
    List Node → Except Error Unit
  | [] => pure ()
  | b :: rest => do
    checkBoundSet m sf vis bnd b
    checkSites m vis bnd (boundSites b)
    checkExprs m sf vis (bnd ++ pairs (boundSites b)) rest

/-- SET_MAP and FUN_CONSTR: the bounding sets of `operands[1..]`, their
patterns, then `operands[0]`. -/
def checkBinderMap (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) : List Node → Except Error Unit
  | [] => pure ()
  | x :: bs => do
    checkBoundSets m sf vis bnd bs
    checkSites m vis bnd (boundsSites bs)
    checkExpr m sf vis (bnd ++ pairs (boundsSites bs)) x

/-- QUANT: the bounding sets of all operands but the last. -/
def checkQuantSets (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) : List Node → Except Error Unit
  | [] => pure ()
  | [_] => pure ()
  | b :: c :: rest => do
    checkBoundSet m sf vis bnd b
    checkQuantSets m sf vis bnd (c :: rest)

/-- QUANT: the last operand. -/
def checkLast (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String)) :
    List Node → Except Error Unit
  | [] => pure ()
  | [x] => checkExpr m sf vis bnd x
  | _ :: c :: rest => checkLast m sf vis bnd (c :: rest)

/-- `check_bound_set`:

    if(b.operands.size() >= 2) check_expr(b.operands[1]);
-/
def checkBoundSet (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String)) :
    Node → Except Error Unit
  | .mk _ _ (_ :: s :: _) _ _ _ _ => checkExpr m sf vis bnd s
  | _ => pure ()

/-- `check_bound_set` on each element, in order. -/
def checkBoundSets (m : Module) (sf : Option String) (vis : Syms)
    (bnd : List (String × String)) : List Node → Except Error Unit
  | [] => pure ()
  | b :: bs => do
    checkBoundSet m sf vis bnd b
    checkBoundSets m sf vis bnd bs

/-- LET: each definition, then its name is checked and bound. -/
def checkLetDefs (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String)) :
    List Definition → Except Error Unit
  | [] => pure ()
  | d :: ds => do
    checkDef m sf vis bnd d
    checkSites m vis bnd [nameSite d]
    checkLetDefs m sf vis (bnd ++ [(nameSite d).pair]) ds

/-- `check_definition`: for a function the bounding sets, then the
parameters (and for a function the bound identifiers), which must differ
from the name, then the body, where for a function also the name is bound.

    if(d.kind == FUNCTION) for(const auto &b : d.bounds) check_bound_set(b);
    bound.emplace_back(d.name, defined_in(d.line));
    for(const auto &p : d.parameters) check_site(p, ...);
    if(d.kind == FUNCTION) for(const auto &b : d.bounds) bind_pattern(b);
    if(d.kind != FUNCTION) bound.erase(bound.begin() + base);
    for(const auto &b : d.body) check_expr(b);
-/
def checkDef (m : Module) (sf : Option String) (vis : Syms) (bnd : List (String × String)) :
    Definition → Except Error Unit
  | .mk .inst _ _ _ _ _ _ _ _ _ => pure ()
  | .mk .function name params bounds body isLocal l c im subs => do
    checkBoundSets m sf vis bnd bounds
    checkSites m vis (bnd ++ [(nameSite (.mk .function name params bounds body isLocal l c im subs)).pair])
      (paramSites (.mk .function name params bounds body isLocal l c im subs) ++
        fnSites (.mk .function name params bounds body isLocal l c im subs))
    checkExprs m sf vis
      (bnd ++ pairs (defBodySites (.mk .function name params bounds body isLocal l c im subs))) body
  | .mk .operator name params bounds body isLocal l c im subs => do
    checkSites m vis (bnd ++ [(nameSite (.mk .operator name params bounds body isLocal l c im subs)).pair])
      (paramSites (.mk .operator name params bounds body isLocal l c im subs) ++
        fnSites (.mk .operator name params bounds body isLocal l c im subs))
    checkExprs m sf vis
      (bnd ++ pairs (defBodySites (.mk .operator name params bounds body isLocal l c im subs))) body
end

/-! ## Module items -/

/-- `declare`: the name of a new module-level item of kind `k` must not
conflict with a visible symbol:

    if(is_core_name(name)) error(...);
    auto other = visible.find(name, [kind](const symt &v) { return clashes(kind, v); });
    if(other) error(..., "multiple definitions of " + name + " (" + describe(*other) + ")");
-/
def redefCheck (m : Module) (vis : Syms) (it : Item) (n : String) (k : SymKind) :
    Except Error Unit :=
  if isCoreName n then throw (redefError m it n builtinDesc)
  else
    match vis.find? (fun p => p.1 == n && clash k p.2) with
    | some p => throw (redefError m it n (symDesc m p.2))
    | none => pure ()

/-- The expressions of the WITH substitutions of an instance. -/
def checkSubsts (m : Module) (vis : Syms) : List (String × Node) → Except Error Unit
  | [] => pure ()
  | s :: ss => do
    checkExpr m none vis [] s.2
    checkSubsts m vis ss

/-- The targets of the WITH substitutions (`check_instance`): each a
CONSTANT or VARIABLE of `M` (whose exports are `ex`), not substituted
before. -/
def checkTargets (m : Module) (it : Item) (M : String) (ex : Syms) :
    List String → List (String × Node) → Except Error Unit
  | _, [] => pure ()
  | seen, p :: ps =>
    if !(ex.any (fun q => q.1 == p.1 && q.2.kind.isDecl)) then
      throw (illegalSubstError m it p.1 M)
    else if seen.contains p.1 then throw (dupSubstError m it p.1)
    else checkTargets m it M ex (seen ++ [p.1]) ps

/-- The CONSTANTs and VARIABLEs of the instantiated module that WITH does
not substitute must be visible (`check_instance`). -/
def checkMissing (m : Module) (vis : Syms) (it : Item) (targets : List String) :
    Syms → Except Error Unit
  | [] => pure ()
  | q :: qs =>
    if q.2.kind.isDecl && !targets.contains q.1 && !isVisible vis [] q.1 then
      throw (missingSubstError m it q.1 q.2.origin)
    else checkMissing m vis it targets qs

/-- The definitions that an unnamed INSTANCE imports must agree in kind and
arity with the visible symbols of the same name. -/
def checkInstConflicts (m : Module) (vis : Syms) (it : Item) (M : String) :
    Syms → Except Error Unit
  | [] => pure ()
  | q :: qs =>
    if q.2.kind.isDecl then checkInstConflicts m vis it M qs
    else
      match vis.find? (fun p => p.1 == q.1 &&
          (decide (p.2.kind ≠ q.2.kind) || decide (p.2.arity ≠ q.2.arity))) with
      | some p => throw (importError m it.line it.column "INSTANCE" M q.1 (symDesc m p.2))
      | none => checkInstConflicts m vis it M qs

/-- An internal error of the model (unreachable, see the proofs). -/
def internalError (m : Module) (msg : String) : Error :=
  { file := m.file, line := 0, column := 0, message := "internal error: " ++ msg,
    exitCode := 2 }

/-- The check of one module-level item (the cases of the `switch`). -/
def checkItem (ms : List Module) (m : Module) (vis : Syms) : Item → Except Error Unit
  | .const d => redefCheck m vis (.const d) d.name .const
  | .var d => redefCheck m vis (.var d) d.name .var
  | .defn d =>
    if d.kind = .inst then pure ()
    else do
      checkDef m (Item.defn d).self vis [] d
      redefCheck m vis (.defn d) d.name .defn
  | .assume a => do
    checkExpr m none vis [] a.expr
    if a.name = "" then pure () else redefCheck m vis (.assume a) a.name .assume
  | .inst i =>
    match exportsOf ms i.module with
    | none => throw (internalError m "exports")
    | some ex => do
      checkSubsts m vis i.substitutions
      checkTargets m (.inst i) i.module ex [] i.substitutions
      checkMissing m vis (.inst i) (i.substitutions.map (·.1)) ex
      checkInstConflicts m vis (.inst i) i.module ex
  | .named d =>
    match exportsOf ms d.instanceModule with
    | none => throw (internalError m "exports")
    | some ex => do
      checkSubsts m vis d.instanceSubstitutions
      checkTargets m (.named d) d.instanceModule ex [] d.instanceSubstitutions
      checkMissing m vis (.named d) (d.instanceSubstitutions.map (·.1)) ex
      redefCheck m vis (.named d) d.name .named

/-- The symbols that an item adds to `visible` (the definitions of the
exports for an unnamed instance); `none` if computing the exports fails. -/
def itemIntro (ms : List Module) (m : Module) : Item → Option Syms
  | .const d => some [(d.name, constSym m d)]
  | .var d => some [(d.name, varSym m d)]
  | .defn d => if d.kind = .inst then some [] else some [(d.name, defSym m d)]
  | .assume a => if a.name = "" then some [] else some [(a.name, assumeSym m a)]
  | .inst i => (exportsOf ms i.module).map instPart
  | .named d => some [(d.name, namedSym m d)]

/-- The items in order, each checked with the symbols introduced before
it. -/
def processItems (ms : List Module) (m : Module) (vis : Syms) :
    List Item → Except Error Unit
  | [] => pure ()
  | it :: rest => do
    checkItem ms m vis it
    match itemIntro ms m it with
    | none => throw (internalError m "exports")
    | some ns => processItems ms m (vis ++ ns) rest

/-- The symbols of one EXTENDS module `e` must not conflict in class with
the symbols of the earlier ones. -/
def checkExtConflicts (m : Module) (e : String) (vis : Syms) : Syms → Except Error Unit
  | [] => pure ()
  | q :: qs =>
    match vis.find? (fun p => p.1 == q.1 && decide (p.2.kind.cls ≠ q.2.kind.cls)) with
    | some p => throw (importError m m.line 1 "EXTENDS" e q.1 (symDesc m p.2))
    | none => checkExtConflicts m e vis qs

/-- The EXTENDS modules in order, each checked against the earlier ones;
the result is the initial `visible`. -/
def processExtends (ms : List Module) (m : Module) (vis : Syms) :
    List String → Except Error Syms
  | [] => pure vis
  | e :: es =>
    match exportsOf ms e with
    | none => throw (internalError m "exports")
    | some ex => do
      checkExtConflicts m e vis ex
      processExtends ms m (vis ++ ex) es

/-- A list with indices from `k`. -/
def indexed {α : Type} (k : Nat) : List α → List (α × Nat)
  | [] => []
  | x :: xs => (x, k) :: indexed (k + 1) xs

/-- The items of a module with their keys (line, column, kind, index), in
the order in which the C++ collects them. -/
def keyedItems (m : Module) : List (Item × (Nat × Nat × Nat × Nat)) :=
  (indexed 0 m.constants).map (fun p => (.const p.1, (p.1.line, p.1.column, 0, p.2))) ++
  (indexed 0 m.variables).map (fun p => (.var p.1, (p.1.line, p.1.column, 1, p.2))) ++
  (indexed 0 m.definitions).map (fun p => (.defn p.1, (p.1.line, p.1.column, 2, p.2))) ++
  (indexed 0 m.assumptions).map (fun p => (.assume p.1, (p.1.line, p.1.column, 3, p.2))) ++
  (indexed 0 m.instances).map (fun p => (.inst p.1, (p.1.line, p.1.column, 4, p.2))) ++
  (indexed 0 m.namedInstances).map
    (fun p => (.named p.1, (p.1.line, p.1.column, 5, p.2)))

/-- The lexicographic order of keys. -/
def keyLtb (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 &&
    (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.2.2 < b.2.2.2)))))

/-- Inserts into a list sorted by key. -/
def insertKeyed {α : Type} (x : α × (Nat × Nat × Nat × Nat)) :
    List (α × (Nat × Nat × Nat × Nat)) → List (α × (Nat × Nat × Nat × Nat))
  | [] => [x]
  | y :: ys => if keyLtb y.2 x.2 then y :: insertKeyed x ys else x :: y :: ys

/-- Insertion sort by key.  The keys are distinct, so this is the order of
`std::stable_sort` by (line, column) of the C++ list. -/
def sortKeyed {α : Type} :
    List (α × (Nat × Nat × Nat × Nat)) → List (α × (Nat × Nat × Nat × Nat))
  | [] => []
  | x :: xs => insertKeyed x (sortKeyed xs)

/-- The items of a module in source order. -/
def sortedItems (m : Module) : List Item :=
  (sortKeyed (keyedItems m)).map (·.1)

/-- `scope_checkert::check` for one module. -/
def checkModule (ms : List Module) (m : Module) : Except Error Unit :=
  match importsKnown ms m with
  | none => throw (internalError m "imports")
  | some false => pure ()
  | some true => do
    let vis ← processExtends ms m [] m.extends_
    processItems ms m vis (sortedItems m)

/-- `check` for each module, in order. -/
def checkModules (ms : List Module) : List Module → Except Error Unit
  | [] => pure ()
  | m :: rest => do
    checkModule ms m
    checkModules ms rest

end TlaFrontend.Scope

namespace TlaFrontend

/-- `tla_check_scopes`: the scope check of the loaded modules (the root
module first).  `Error.file` is the file of the module. -/
def checkScopes (modules : List Module) : Except Error Unit :=
  Scope.checkModules modules modules

end TlaFrontend
