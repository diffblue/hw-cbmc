/-
  Built-in implementations of DPI-C imports (35.5).

  svsim cannot call C code.  Instead, an `import "DPI-C"` function whose C
  name is in the table of `dpiBuiltin` is simulated by Lean code; these are
  the imports of the UVM library (`dpi/uvm_regex.cc`, `uvm_svcmd_dpi.c`,
  `uvm_hdl.c`).  The call of any other imported subroutine is
  `unsupported`.

  `dpiBuiltin` is pure: it receives the values of the formal arguments (in
  order; those of `output` formals are the defaults) and the state, and
  returns the result, the values of `output`/`inout` formals, writes to
  signals (done by the caller), diagnostics, and the new state.
-/
import simulation.State

namespace SV.Sim

open SV

structure DpiRes where
  ret : Val := .null
  /-- per formal, the value to be written to an `output`/`inout` actual -/
  outs : List (Option Val) := []
  /-- signals to write (hierarchical deposit) -/
  writes : List (Nat × Val) := []
  /-- diagnostics, for stderr -/
  msgs : List String := []
  st : State

/-- The C names of the built-in DPI imports. -/
def dpiBuiltinNames : List String :=
  ["uvm_dpi_get_next_arg_c", "uvm_dpi_get_tool_name_c", "uvm_dpi_get_tool_version_c",
   "uvm_re_match", "uvm_glob_to_re", "uvm_dpi_regcomp", "uvm_dpi_regexec", "uvm_dpi_regfree",
   "uvm_hdl_check_path", "uvm_hdl_deposit", "uvm_hdl_force", "uvm_hdl_release",
   "uvm_hdl_release_and_read", "uvm_hdl_read"]

def dpiInt (n : Int) : Val := .bv (BV.ofInt 32 n)

/-- `uvm_glob_to_re` of `uvm_regex.cc`: a glob becomes a regular
expression enclosed in `/`. -/
def uvmGlobToRe (glob : String) : String :=
  let g := glob.toList
  let n := g.length
  if n > 2040 then glob
  else if n == 0 || (n == 1 && g.head! == '/') then "/^$/"
  else if g.head! == '/' && g.getLast! == '/' then glob
  else
    let body := g.flatMap fun c =>
      match c with
      | '*' => ['.', '*']
      | '+' => ['.', '+']
      | '.' => ['\\', '.']
      | '?' => ['.']
      | '[' => ['\\', '[']
      | ']' => ['\\', ']']
      | '(' => ['\\', '(']
      | ')' => ['\\', ')']
      | c => [c]
    let body := (if g.head! != '^' then ['^'] else []) ++ body
    let body := if body.getLast! != '$' then body ++ ['$'] else body
    String.ofList ('/' :: body ++ ['/'])

/-- `uvm_re_match`: 0 if `str` matches, else a nonzero `regexec` or
`regcomp` code (the `/` around the expression are removed). -/
def uvmReMatch (re str : String) : Int × List String :=
  let cs := re.toList
  let rex :=
    if cs.length > 1 && cs.head! == '/' && cs.getLast! == '/' then
      String.ofList (cs.dropLast.drop 1)
    else re
  match Re.compile rex with
  | .error code =>
    (code, [s!"UVM_ERROR uvm_re_match : invalid glob or regular expression: |{re}| (regcomp error {code})"])
  | .ok r => (if r.search str then 0 else 1, [])

/-- Resolve a hierarchical path (names separated by `.`, optionally
starting with `$root.`) to a signal.  The names of generate blocks are
keys of the scopes, so `top.g[1].x` works; selects of a variable and
paths through class objects are not resolved. -/
def dpiLookupSig (s : State) (path : String) : Option Nat := Id.run do
  let parts := (path.splitOn ".").toArray
  let parts := if parts[0]? == some "$root" then parts.extract 1 parts.size else parts
  if parts.isEmpty then return none
  let mut sc := s.rootScope
  for k in [0:parts.size] do
    match (s.scopes[sc]?).bind (·.names.get? parts[k]!) with
    | some (.scope c) => if k + 1 < parts.size then sc := c else return none
    | some (.sig id) => return if k + 1 == parts.size then some id else none
    | _ => return none
  return none

/-- The width of a signal that is a bit vector. -/
def dpiSigWidth (s : State) (id : Nat) : Option Nat :=
  match s.vals[id]? with
  | some (.bv v) => some v.w
  | _ => none

/-- Run the built-in import with C name `name`, or `none` if there is
none.  `args` are the values of the formals. -/
def dpiBuiltin (name : String) (args : List Val) (st : State) : Option DpiRes :=
  let str (i : Nat) : String := match args[i]? with | some (.str x) => x | _ => ""
  let a0 : Option Val := args[0]?
  let a1 : Option Val := args[1]?
  let res (r : Val) : Option DpiRes := some { ret := r, st }
  match name with
  -- command line (uvm_svcmd_dpi.c): the argument vector is the tool name
  -- followed by the design arguments; `init == 1` restarts, and `NULL`
  -- (the empty string) is returned at the end
  | "uvm_dpi_get_next_arg_c" =>
    let init := match a0 with | some (.bv v) => v.a == 1 && v.b == 0 | _ => false
    let pos := if init then 0 else st.argPos
    let argv := "svsim" :: st.opts.args
    match argv[pos]? with
    | some a => some { ret := .str a, st := { st with argPos := pos + 1 } }
    | none => some { ret := .str "", st := { st with argPos := pos } }
  | "uvm_dpi_get_tool_name_c" => res (.str "svsim")
  | "uvm_dpi_get_tool_version_c" => res (.str s!"Lean {Lean.versionString}")
  | "uvm_re_match" =>
    let (c, msgs) := uvmReMatch (str 0) (str 1)
    some { ret := dpiInt c, msgs, st }
  | "uvm_glob_to_re" => res (.str (uvmGlobToRe (str 0)))
  | "uvm_dpi_regcomp" =>
    match Re.compile (str 0) with
    | .ok r =>
      let st' := { st with regexes := st.regexes.push (some r) }
      some { ret := .chandle st'.regexes.size, st := st' }
    | .error c =>
      some { ret := .null, st, msgs :=
        [s!"UVM_ERROR uvm_dpi_regcomp : Unable to compile regex: |{str 0}| (regcomp error {c})"] }
  | "uvm_dpi_regexec" =>
    match a0 with
    | some (.chandle n) =>
      match st.regexes[n - 1]? with
      | some (some r) => res (dpiInt (if r.search (str 1) then 0 else 1))
      | _ => res (dpiInt 1)
    | _ => res (dpiInt 1)
  | "uvm_dpi_regfree" =>
    match a0 with
    | some (.chandle n) =>
      some { st := { st with regexes := st.regexes.modify (n - 1) fun _ => none } }
    | _ => some { st }
  -- hierarchical access (uvm_hdl.c)
  | "uvm_hdl_check_path" =>
    res (dpiInt (if (dpiLookupSig st (str 0)).isSome then 1 else 0))
  | "uvm_hdl_read" =>
    match dpiLookupSig st (str 0) with
    | some id =>
      match st.vals[id]? with
      | some (.bv v) =>
        some { ret := dpiInt 1, outs := [none, some (.bv (v.resize 1024 false))], st }
      | _ => res (dpiInt 0)
    | none => res (dpiInt 0)
  | "uvm_hdl_deposit" =>
    match dpiLookupSig st (str 0), a1 with
    | some id, some (.bv v) =>
      -- a net is not deposited: its value is that of its drivers
      match dpiSigWidth st id, st.sigs[id]? with
      | some w, some si =>
        if si.isNet then res (dpiInt 0)
        else some { ret := dpiInt 1, writes := [(id, .bv (v.resize w false))], st }
      | _, _ => res (dpiInt 0)
    | _, _ => res (dpiInt 0)
  -- `force` and `release` need the procedural continuous assignment
  -- machinery with a path given at run time; they report failure (0)
  | "uvm_hdl_force" | "uvm_hdl_release" | "uvm_hdl_release_and_read" => res (dpiInt 0)
  | _ => none

end SV.Sim
