/-
  The declared types of the signals, for the traces of EBMC
  (`bridge/README.md`, "Types").

  A signal of the netlist is a plain bit vector.  The types say how its
  value is shown: the member of an enum, the members of a packed structure
  or union, a signed number.  They have no effect on the netlist.
-/
import synthesis.Synth
import synthesis.Print

namespace SV.Synth

open SV

/-- The enums in type `t`, as the lists of their names. -/
def enumsOf : (fuel : Nat) → (t : Ty) → List (List String)
  | 0, _ => []
  | fuel + 1, t =>
    match t with
    | .enum _ _ is => [is.map (·.1)]
    | .packedArr e _ | .unpacked e _ => enumsOf fuel e
    | .struct _ _ _ _ ms => ms.toList.flatMap fun (_, mt) => enumsOf fuel mt
    | _ => []

/-- Is an enum declared in the data type `dt` (not only referred to by the
name of a type)? -/
def declaresEnum : (fuel : Nat) → (dt : DataType Ann) → Bool
  | 0, _ => false
  | fuel + 1, dt =>
    match dt with
    | .enum .. => true
    | .struct _ _ _ ms _ => ms.any fun | .mk mt _ _ => declaresEnum fuel mt
    | _ => false

/-- Record the enums that the data type `dt`, whose type is `ty`, declares
in the current scope (6.19). -/
def noteEnums (dt : DataType Ann) (ty : Ty) : SM Unit := do
  if !(← get).mc.nondet || !declaresEnum aggFuel dt then return
  let es := enumsOf aggFuel ty
  modify fun s =>
    let scopes := s.scopes
    let s := { s with scopes := #[] }
    { s with scopes := scopes.modify s.cur fun sc => { sc with enums := es ++ sc.enums } }

/-- The scope that declares the enum with the names `ns`, for a signal of
scope `sid`: `sid` or a scope around it, else a scope around the instance
(the type is the value of a type parameter), else any other one (the type
is from a package or an interface). -/
def enumScope (scopes : Array ScopeInfo) (ns : List String) (sid : Nat) : Nat :=
  let has (i : Nat) : Bool := (scopes[i]?.map (·.enums.contains ns)).getD false
  let up (next : ScopeInfo → Option Nat) : Option Nat :=
    let rec go : Nat → Nat → Option Nat
      | 0, _ => none
      | fuel + 1, i => if has i then some i else (scopes[i]?.bind next).bind (go fuel)
    go scopes.size sid
  ((up (·.parent)).orElse fun _ => (up fun sc => sc.instParent <|> sc.parent).orElse fun _ =>
    (List.range scopes.size).find? has).getD sid

/-- The declared type `t` of a signal of scope `sid` in JSON; the names of
the members of an enum have the prefix of the scope that declares them. -/
def tyJson (s : SynSt) (sid : Nat) : (fuel : Nat) → (t : Ty) → String
  | 0, _ => "null"
  | fuel + 1, t =>
    let str := Rtl.jsonStr
    let bits (w : Nat) (signed : Bool) :=
      s!"\{\"kind\": \"bits\", \"width\": {w}, \"signed\": {signed}}"
    let array (rs : List Rng) (elem : String) := rs.foldr (init := elem) fun r e =>
      s!"\{\"kind\": \"array\", \"left\": {r.msb}, \"right\": {r.lsb}, \"element\": {e}}"
    match t with
    | .logic _ false [] => "{\"kind\": \"bit\"}"
    | .logic _ true [] => bits 1 true
    | .logic _ sg ds => array ds.dropLast (bits ((ds.getLast?.map (·.width)).getD 1) sg)
    | .enum _ b is =>
      let sc := enumScope s.scopes (is.map (·.1)) sid
      let pfx := if sc == s.unitScope then "$unit::" else
        let path := (s.scopes[sc]?.map (·.path)).getD ""
        if (path.splitOn "::").length > 1 then path else s!"{s.topName}.{path}"
      -- the names with x or z bits have no two-valued value
      let is := is.filter fun (_, v) => !isEnumXZValue v
      let names := is.map fun (n, v) =>
        s!"\{\"name\": {str (pfx ++ n)}, \"value\": {str (Rtl.hexDigits (v % (2 ^ b.width : Nat)).toNat)}}"
      s!"\{\"kind\": \"enum\", \"base\": {tyJson s sid fuel b}, \"names\": {Rtl.jsonList names}}"
    | .struct _ k true _ ms =>
      let members := ms.toList.map fun (n, mt) =>
        s!"\{\"name\": {str n}, \"type\": {tyJson s sid fuel mt}}"
      s!"\{\"kind\": {str (if k == .struct then "struct" else "union")}, \"members\": {Rtl.jsonList members}}"
    | .packedArr e ds => array ds (tyJson s sid fuel e)
    | .real k => s!"\{\"kind\": {str (if k == .shortreal then "shortreal" else "real")}}"
    | .event => "{\"kind\": \"event\"}"
    | t => bits t.width t.signed

/-- Is the value of a signal of type `t` an unsigned number, or a single
bit?  These are shown without a type. -/
def plainTy : Ty → Bool
  | .logic _ false [] => true
  | .logic _ false [r] => r.width > 1
  | .atom _ false => true
  | _ => false

/-- The types of the signals. -/
structure SigTypes where
  /-- the types, in JSON -/
  types : Array String := #[]
  /-- the signals and the numbers of their types -/
  sigs  : Array (Nat × Nat) := #[]

/-- The types of the signals that are not plain bit vectors (`plainTy`). -/
def sigTypes (s : SynSt) : SigTypes := Id.run do
  let mut out : SigTypes := {}
  let mut index : Std.HashMap String Nat := {}
  -- the elements of an array have the same type
  let mut last : Option (Ty × Nat × Nat) := none
  for (sig, ty, sid) in s.sigTys do
    if let some (ty', sid', i) := last then
      if sid == sid' && ty == ty' then
        out := { out with sigs := out.sigs.push (sig, i) }
        continue
    let j := tyJson s sid aggFuel ty
    let i := index.getD j out.types.size
    if i == out.types.size then
      index := index.insert j i
      out := { out with types := out.types.push j }
    out := { out with sigs := out.sigs.push (sig, i) }
    last := some (ty, sid, i)
  return out

end SV.Synth
