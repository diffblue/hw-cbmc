/-
Module: Loading modules

The front half of `tla_ebmc_languaget::transition_system`: scanning and
parsing the root module and the modules it EXTENDS or INSTANCEs
(`tla_load_modules` in `src/tlalang/tla_load.cpp`, quoted below without
the tables and `check_cycles`), followed by `tla_check_scopes`.

    std::vector<tla_modulet> tla_load_modules(const std::string &root_file)
    {
      std::vector<tla_modulet> modules;
      modules.push_back(tla_parse(tla_read_file(root_file), root_file));
      const auto directory = std::filesystem::path(root_file).parent_path();
      std::set<std::string> loaded{modules.front().name};
      for(std::size_t i = 0; i < modules.size(); i++)
      {
        for(const auto &name : imports(modules[i]))
        {
          if(is_builtin_module(name) || loaded.count(name))
            continue;
          auto path = directory / (name + ".tla");
          if(!std::filesystem::exists(path))
          {
            loaded.insert(name);
            static const std::set<std::string> library = { "Bags", ... };
            if(library.count(name))
              continue;
            throw ebmc_errort{}.with_exit_code(1)
              << "module " << name << " not found (looked for " << path.string()
              << ")";
          }
          loaded.insert(name);
          modules.push_back(
            tla_parse(tla_read_file(path.string()), path.string()));
          if(modules.back().name != name)
            throw ebmc_errort{}.with_exit_code(1)
              << path.string() << " contains module " << modules.back().name
              << ", expected " << name;
        }
      }
      check_cycles(modules);
      return modules;
    }

The loop is breadth-first; a module is loaded at most once, so the number
of iterations is bounded by the number of distinct module names, which the
fuel below over-approximates by the number of `.tla` files that can be read
(each iteration reads one).  Errors without a location (the C++ throws them
without `with_location`) have an empty file and line 0.
-/
import TlaFrontend.Impl.ParserModule
import TlaFrontend.Impl.Scanner
import TlaFrontend.Impl.Scope

namespace TlaFrontend.Load

/-- `is_builtin_module`: the modules that are implemented natively. -/
def builtinModules : List String :=
  ["Naturals", "Integers", "FiniteSets", "TLC", "TLAPS", "Sequences"]

/-- The library modules that are rejected later when they are not found. -/
def libraryModules : List String :=
  ["Bags", "Reals", "Json", "Randomization", "TLCExt", "RealTime", "Toolbox",
   "SequencesExt", "Functions", "FiniteSetsExt", "Folds", "Graphs", "Bitwise",
   "IOUtils", "CSV", "VectorClocks", "Combinatorics", "Relation", "Statistics",
   "BagsExt", "DyadicRationals", "UndirectedGraphs", "HTML", "SVG", "ShiViz",
   "GraphViz", "DifferentialEquations", "CBOR"]

/-- An error without a location (exit code 1), as the loader throws. -/
def plainError (message : String) : Error :=
  { file := "", line := 0, column := 0, message, exitCode := 1 }

/-- `std::filesystem::path(f).parent_path()` for the paths that occur: the
text before the last `/` (`/` for a file in the root directory), or empty. -/
def parentPath (f : String) : String :=
  let parts := f.splitOn "/"
  if parts.length ≤ 1 then ""
  else
    let d := "/".intercalate parts.dropLast
    if d.isEmpty then "/" else d

/-- `directory / (name + ".tla")`. -/
def modulePath (directory name : String) : String :=
  if directory.isEmpty then name ++ ".tla"
  else if directory.endsWith "/" then directory ++ name ++ ".tla"
  else directory ++ "/" ++ name ++ ".tla"

/-- `tla_parse(read_file(f), f)`. -/
def parseFile (f : String) : ExceptT Error IO Module := do
  let text ← (IO.FS.readBinFile f).toBaseIO >>= fun
    | .ok t => pure t
    | .error _ => throw (plainError s!"failed to open {f}")
  match scan text f with
  | .error e => throw e
  | .ok toks =>
    match parseTokens toks f with
    | .error e => throw e
    | .ok m => pure m

/-- The imports of a module, in the order of `load_modules`. -/
def imports (m : Module) : List String :=
  m.extends_ ++ m.instances.map (·.module) ++
    m.namedInstances.map (·.instanceModule)

/-- The inner loop over the imports of one module. -/
def loadImports (directory : String) :
    List String → Array Module → List String → ExceptT Error IO (Array Module × List String)
  | [], modules, loaded => pure (modules, loaded)
  | name :: rest, modules, loaded => do
    if builtinModules.contains name || loaded.contains name then
      loadImports directory rest modules loaded
    else
      let path := modulePath directory name
      if !(← (System.FilePath.pathExists path : IO Bool)) then
        if libraryModules.contains name then
          loadImports directory rest modules (name :: loaded)
        else
          throw (plainError s!"module {name} not found (looked for {path})")
      else
        let m ← parseFile path
        if m.name != name then
          throw (plainError s!"{path} contains module {m.name}, expected {name}")
        loadImports directory rest (modules.push m) (name :: loaded)

/-- The outer loop of `load_modules`, from module `i` on; `fuel` bounds the
number of modules (see the module header). -/
def loadFrom (directory : String) :
    Nat → Nat → Array Module → List String → ExceptT Error IO (Array Module)
  | 0, _, _, _ => throw (plainError "internal error: too many modules")
  | fuel + 1, i, modules, loaded => do
    if h : i < modules.size then
      let (modules', loaded') ← loadImports directory (imports modules[i]) modules loaded
      loadFrom directory fuel (i + 1) modules' loaded'
    else
      pure modules

/-- The maximal number of modules: every loaded module other than the root
has a distinct name and its own `.tla` file; the C++ loop has no such bound,
but no corpus comes close. -/
def maxModules : Nat := 100000

/-- The state of the depth-first search of `check_cycles`: the modules
visited completely (`BLACK`) and the stack of modules being visited
(`GREY`), innermost first. -/
structure CycleState where
  done : List String := []
  stack : List String := []

mutual
/-- `visit` in `check_cycles`: the search from `name`; `fuel` bounds the
depth, which is at most the number of modules. -/
def visit (modules : Array Module) :
    Nat → String → CycleState → Except Error CycleState
  | 0, _, _ => .error (plainError "internal error: module graph too deep")
  | fuel + 1, name, st =>
    match modules.find? (·.name == name) with
    | none => .ok st
    | some m => do
      let st ← visitImports modules fuel (imports m)
        { st with stack := name :: st.stack }
      pure { done := name :: st.done, stack := st.stack.drop 1 }

/-- The loop over the imports of a module in `visit`. -/
def visitImports (modules : Array Module) :
    Nat → List String → CycleState → Except Error CycleState
  | _, [], st => .ok st
  | fuel, i :: rest, st =>
    if !(modules.any (·.name == i)) then
      visitImports modules fuel rest st -- a built-in or library module
    else if st.stack.contains i then
      let cycle := (st.stack.takeWhile (· != i) ++ [i]).reverse
      .error (plainError ("circular dependency of modules: " ++
        " -> ".intercalate (cycle ++ [i])))
    else if st.done.contains i then
      visitImports modules fuel rest st
    else do
      let st ← visit modules fuel i st
      visitImports modules fuel rest st
end

/-- `check_cycles` in `tla_load.cpp`: SANY rejects circular EXTENDS
and INSTANCE dependencies; the first cycle that a depth-first search from
the modules in load order finds is reported. -/
def checkCycles (modules : Array Module) : Except Error Unit := do
  let mut st : CycleState := {}
  for m in modules do
    if !st.done.contains m.name then
      st ← visit modules (modules.size + 1) m.name st
  pure ()

/-- `load_modules` followed by `tla_check_scopes`. -/
def loadAndCheck (root : String) : ExceptT Error IO (Array Module) := do
  let m ← parseFile root
  let modules ← loadFrom (parentPath root) maxModules 0 #[m] [m.name]
  match checkCycles modules with
  | .ok () => pure ()
  | .error e => throw e
  match checkScopes modules.toList with
  | .ok () => pure modules
  | .error e => throw e

end TlaFrontend.Load
