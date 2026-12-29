/-
  Covergroups (Clause 19 of IEEE 1800-2017) as types: the predefined
  members of a covergroup, a coverpoint and a cross (19.7, 19.8, 19.10),
  and the class information that makes a covergroup type a type of
  handles.

  A covergroup `cg` is entered into `Env.classes` like a class, under
  the key `cg` (`C::cg` for a covergroup embedded in the class `C`,
  19.4), and each of its coverpoints and crosses `x` under `cg::x`, as
  for nested classes (8.23).  So a variable of a covergroup type is a
  handle, `c.x.option.weight`, `cg::type_option.goal`, `c.sample(...)`
  and `cg::get_coverage()` are typed as members and methods of classes,
  and the arguments of `new` and `sample` are checked against the formal
  arguments of the covergroup.
-/
import elaboration.Env

namespace SV
namespace Cover

/-- The syntactic levels of coverage options (19.7). -/
abbrev Level := CoverLevel

def _root_.SV.CoverLevel.text : CoverLevel → String
  | .group => "covergroup" | .point => "coverpoint" | .cross => "cross"

private def bit : Ty := Ty.bit1 false

/-- The members of `option` at each level, with their types: the
structures of 19.10 (Table 19-1 and Table 19-2 of 19.7).  1800-2017 has
no option `cross_auto_bin_max`. -/
def optionMembers : Level → List (String × Ty)
  | .group =>
    [("name", .string), ("weight", Ty.int), ("goal", Ty.int), ("comment", .string),
     ("at_least", Ty.int), ("auto_bin_max", Ty.int), ("cross_num_print_missing", Ty.int),
     ("detect_overlap", bit), ("per_instance", bit), ("get_inst_coverage", bit)]
  | .point =>
    [("weight", Ty.int), ("goal", Ty.int), ("comment", .string), ("at_least", Ty.int),
     ("auto_bin_max", Ty.int), ("detect_overlap", bit)]
  | .cross =>
    [("weight", Ty.int), ("goal", Ty.int), ("comment", .string), ("at_least", Ty.int),
     ("cross_num_print_missing", Ty.int)]

/-- The members of `type_option` at each level (19.7.1, Table 19-3 and
Table 19-4). -/
def typeOptionMembers : Level → List (String × Ty)
  | .group =>
    [("weight", Ty.int), ("goal", Ty.int), ("comment", .string), ("strobe", bit),
     ("merge_instances", bit), ("distribute_first", bit)]
  | _ => [("weight", Ty.int), ("goal", Ty.int), ("comment", .string)]

/-- The type of the member `option` (or `type_option`) at a level: an
unpacked structure (19.10). -/
def optionTy (l : Level) (isType : Bool) : Ty :=
  .struct (some s!"{l.text}_{if isType then "type_option" else "option"}") .struct false false
    (Members.ofList (if isType then typeOptionMembers l else optionMembers l))

/-- The options that, set at the covergroup level, are the default of
the option of the same name of the coverpoints and crosses (19.7,
Table 19-2): all but `weight`, `goal`, `comment`, `per_instance` (and
`name` and `get_inst_coverage`, which coverpoints and crosses do not
have). -/
def inherited : List String :=
  ["at_least", "auto_bin_max", "cross_num_print_missing", "detect_overlap"]

/-- The name of the coverpoint `cp`, the `i`-th item of its covergroup:
its label; without a label, the name of the variable that is its
expression (19.5); otherwise `<i+1>`, a name that no identifier has. -/
def pointName (i : Nat) (cp : Coverpoint α) : String :=
  match cp.label, cp.e with
  | some l, _ => l
  | none, .ident _ none n => n
  | none, _ => s!"<{i + 1}>"

/-- The name of the cross `x`, the `i`-th item of its covergroup. -/
def crossName (i : Nat) (x : Cross α) : String := x.label.getD s!"<{i + 1}>"

/-- A coverpoint in a message: a coverpoint without a label whose
expression is not a variable has no name. -/
def pointText (name : String) : String :=
  if name.startsWith "<" then "the coverpoint" else s!"coverpoint '{name}'"

/-- A cross in a message: a cross without a label is named by its items. -/
def crossText (name : String) (items : List String) : String :=
  if name.startsWith "<" then s!"the cross of {", ".intercalate items}" else s!"cross '{name}'"

/-- The names of the coverpoints that the covergroup declares. -/
def pointNames (cg : Covergroup α) : List String :=
  cg.items.zipIdx.filterMap fun
    | (.point cp, i) => some (pointName i cp)
    | _ => none

/-- The coverpoints and crosses of a covergroup with their names, in
order: a cross item that is not the name of a coverpoint is a variable,
for which the cross declares an implicit coverpoint of its name (19.6),
listed before the first cross that uses it. -/
def itemNames (cg : Covergroup α) : List (String × Level) := Id.run do
  let pts := pointNames cg
  let mut out : Array (String × Level) := #[]
  for (it, i) in cg.items.zipIdx do
    match it with
    | .option _ => pure ()
    | .point cp => out := out.push (pointName i cp, .point)
    | .cross x =>
      for (_, n) in x.items do
        unless pts.contains n || out.any (·.1 == n) do out := out.push (n, .point)
      out := out.push (crossName i x, .cross)
  return out.toList

/-- The built-in members of every covergroup: a coverpoint or cross
cannot have one of these names. -/
def reserved : List String :=
  ["new", "sample", "get_coverage", "get_inst_coverage", "set_inst_name", "start", "stop",
   "option", "type_option"]

/-- The signature of a list of formal arguments: their types, the number
of leading arguments without a default, and their names (as in
`Sym.subr`). -/
abbrev Formals := List Ty × Nat × List (String × Bool)

/-- The predefined members of a covergroup, coverpoint or cross (19.8,
Table 19-5; 19.10) with their qualifiers: `get_coverage` and
`type_option` belong to the type. -/
def members (l : Level) (new sample : Formals) (items : List (String × Ty)) :
    Scope × Std.HashMap String Quals :=
  let real : Ty := .real .real
  let coverage (static : Bool) : Sym × Bool :=
    (.subr false real [Ty.int, Ty.int] 0 [("covered_bins", true), ("total_bins", true)], static)
  let common : List (String × Sym × Bool) :=
    [("get_coverage", coverage true), ("get_inst_coverage", coverage false),
     ("start", .subr false .void [] 0 [], false), ("stop", .subr false .void [] 0 [], false),
     ("option", .var (optionTy l false) false, false),
     ("type_option", .var (optionTy l true) false, true)]
  let group : List (String × Sym × Bool) :=
    if l == .group then
      [("new", .subr false .void new.1 new.2.1 new.2.2, false),
       ("sample", .subr false .void sample.1 sample.2.1 sample.2.2, false),
       ("set_inst_name", .subr false .void [.string] 1 [("name", false)], false)]
    else []
  let all := common ++ group ++ items.map fun (n, t) => (n, Sym.constVar t, false)
  (all.foldl (fun sc (n, s, _) => sc.insert n s) {},
   all.foldl (fun q (n, _, st) => if st then q.insert n { isStatic := true } else q) {})

/-- The classes of a covergroup with the key `key`: the covergroup, and
its coverpoints and crosses under `key::name`; `owner` is the class of an
embedded covergroup (19.4). -/
def classInfos (key : String) (cg : Covergroup α) (new sample : Formals)
    (owner : Option String) : List (String × ClassInfo) :=
  let items := itemNames cg
  let (ms, qs) := members .group new sample (items.map fun (n, _) => (n, Ty.cls (key ++ "::" ++ n)))
  (key, { name := key, base := none, isVirtual := false, members := ms, quals := qs,
          cover := some .group, coverOwner := owner }) ::
  items.map fun (n, l) =>
    let k := key ++ "::" ++ n
    let (ms, qs) := members l ([], 0, []) ([], 0, []) []
    (k, { name := k, base := none, isVirtual := false, members := ms, quals := qs, cover := some l,
          coverOwner := owner })

/-- Enter the classes of a covergroup into the classes `cs`. -/
def register (cs : Std.HashMap String ClassInfo) (key : String) (cg : Covergroup α)
    (new sample : Formals) (owner : Option String := none) : Std.HashMap String ClassInfo :=
  (classInfos key cg new sample owner).foldl (fun cs (k, ci) => cs.insert k ci) cs

/-- Is the class `k` a covergroup, a coverpoint or a cross? -/
def isCover (env : Env) (k : String) : Bool :=
  ((env.classes.get? k).bind (·.cover)).isSome

end Cover
end SV
