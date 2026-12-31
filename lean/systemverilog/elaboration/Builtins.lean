/-
  Types of system functions (Clause 20, 16.9.3) and of the built-in
  methods of strings (6.16), arrays (7.5, 7.9, 7.10, 7.12) and enums
  (6.19.5).
-/
import elaboration.Types

namespace SV

/-- The simple type named by a `simple_type` keyword (6.24.1). -/
def SimpleType.ty : SimpleType → Ty
  | .vec .bit => .logic false false []
  | .vec _ => .logic true false []
  | .atom k => .atom k k.defaultSigned
  | .real k => .real k
  | .string => .string

/-- System functions that may appear in expressions, with their result
type given the self-determined argument types (Clause 20). -/
def sysFunTy (n : String) (args : List Ty) : Option Ty :=
  let integer := Ty.atom .integer true
  match n, args with
  | "$signed", [t] => t.intInfo?.map fun i => .bv i.width true i.fs
  | "$unsigned", [t] => t.intInfo?.map fun i => .bv i.width false i.fs
  | "$bits", [_] => some integer
  | "$clog2", [t] => if t.isNumeric then some integer else none
  -- array query functions (20.7): an array, integral or string argument
  | "$size", t :: _ | "$left", t :: _ | "$right", t :: _ | "$low", t :: _ | "$high", t :: _
  | "$increment", t :: _ | "$dimensions", t :: _ | "$unpacked_dimensions", t :: _ =>
    if t.isIntegral || t matches .unpacked .. || t matches .string then some integer else none
  | "$countones", [_] | "$countbits", _ => some Ty.int
  | "$onehot", [_] | "$onehot0", [_] | "$isunknown", [_] => some (.bit1 false)
  | "$time", [] => some (.atom .time false)
  | "$stime", [] => some (.bv 32 false false)
  | "$realtime", [] => some (.real .realtime)
  | "$random", _ => some integer
  | "$urandom", _ | "$urandom_range", _ => some (.atom .int false)
  | "$itor", [_] | "$bitstoreal", [_] => some (.real .real)
  | "$rtoi", [_] => some integer
  | "$realtobits", [_] => some (.bv 64 false false)
  | "$shortrealtobits", [_] => some (.bv 32 false false)
  | "$bitstoshortreal", [_] => some (.real .shortreal)
  -- sampled value functions (16.9.3)
  | "$sampled", [t] => some t
  | "$past", t :: _ => some t
  | "$rose", _ | "$fell", _ | "$stable", _ | "$changed", _ => some (.bit1 false)
  -- the global clock (14.14) as an event
  | "$global_clock", [] => some (.bit1 false)
  -- global clocking sampled value functions (16.9.4)
  | "$past_gclk", [t] | "$future_gclk", [t] => some t
  | "$rose_gclk", [_] | "$fell_gclk", [_] | "$stable_gclk", [_] | "$changed_gclk", [_]
  | "$rising_gclk", [_] | "$falling_gclk", [_] | "$steady_gclk", [_] | "$changing_gclk", [_] =>
    some (.bit1 false)
  | "$sformatf", _ | "$typename", _ | "$psprintf", _ => some .string
  | "$test$plusargs", _ | "$value$plusargs", _ | "$fopen", _ | "$feof", _
  | "$fgetc", _ | "$fscanf", _ | "$sscanf", _ | "$fgets", _ => some integer
  | "$ln", _ | "$log10", _ | "$exp", _ | "$sqrt", _ | "$pow", _ | "$floor", _
  | "$ceil", _ | "$sin", _ | "$cos", _ | "$tan", _ | "$asin", _ | "$acos", _
  | "$atan", _ | "$atan2", _ | "$hypot", _ | "$sinh", _ | "$cosh", _
  | "$tanh", _ | "$asinh", _ | "$acosh", _ | "$atanh", _ => some (.real .real)
  -- dynamic cast (8.16, 6.24.2): as a function, 1 on success
  | "$cast", [_, _] => some Ty.int
  -- is a parameter `$` (20.6.3)
  | "$isunbounded", [_] => some (.bit1 false)
  -- probabilistic distribution functions (20.15)
  | "$dist_uniform", [_, _, _] | "$dist_normal", [_, _, _] | "$dist_erlang", [_, _, _]
  | "$dist_exponential", [_, _] | "$dist_poisson", [_, _] | "$dist_chi_square", [_, _]
  | "$dist_t", [_, _] => some integer
  -- stochastic analysis (20.16): `$q_full` is a function
  | "$q_full", [_, _] => some integer
  -- coverage control (20.14)
  | "$coverage_control", [_, _, _, _] | "$coverage_get_max", [_, _, _]
  | "$coverage_get", [_, _, _] | "$coverage_merge", [_, _] | "$coverage_save", [_, _] =>
    some integer
  | "$get_coverage", [] => some (.real .real)
  -- file I/O (21.3)
  | "$ferror", [_, _] | "$fread", _ | "$fseek", [_, _, _] | "$ftell", [_] | "$rewind", [_]
  | "$ungetc", [_, _] => some integer
  | _, _ => none

/-- Names of system tasks (used as statements). -/
def isSysTask (n : String) : Bool :=
  ["$display", "$displayb", "$displayh", "$displayo", "$write", "$writeb",
   "$writeh", "$writeo", "$strobe", "$monitor", "$monitoron", "$monitoroff",
   "$finish", "$stop", "$exit", "$fatal", "$error", "$warning", "$info",
   "$fdisplay", "$fwrite", "$fclose", "$readmemh", "$readmemb", "$writememh",
   "$writememb", "$dumpfile", "$dumpvars", "$dumpon", "$dumpoff", "$dumpall",
   "$printtimescale", "$timeformat", "$assertoff", "$asserton", "$assertkill",
   "$srandom", "$sformat", "$swrite",
   -- the remaining tasks of Clauses 20 and 21
   "$fdisplayb", "$fdisplayh", "$fdisplayo", "$fwriteb", "$fwriteh", "$fwriteo",
   "$fstrobe", "$fstrobeb", "$fstrobeh", "$fstrobeo", "$fmonitor", "$fmonitorb",
   "$fmonitorh", "$fmonitoro", "$monitorb", "$monitorh", "$monitoro", "$strobeb",
   "$strobeh", "$strobeo", "$swriteb", "$swriteh", "$swriteo", "$fflush",
   "$dumpflush", "$dumplimit", "$dumpports", "$dumpportsall", "$dumpportsflush",
   "$dumpportslimit", "$dumpportsoff", "$dumpportson",
   "$assertcontrol", "$assertpasson", "$assertpassoff", "$assertfailon",
   "$assertfailoff", "$assertnonvacuouson", "$assertvacuousoff",
   "$q_initialize", "$q_add", "$q_remove", "$q_exam",
   "$set_coverage_db_name", "$load_coverage_db",
   "$async$and$array", "$async$nand$array", "$async$or$array", "$async$nor$array",
   "$sync$and$array", "$sync$nand$array", "$sync$or$array", "$sync$nor$array",
   "$async$and$plane", "$async$nand$plane", "$async$or$plane", "$async$nor$plane",
   "$sync$and$plane", "$sync$nand$plane", "$sync$or$plane", "$sync$nor$plane",
   -- SDF back-annotation (32.3)
   "$sdf_annotate"].contains n

/-- Built-in methods (6.16, 6.19.5, 7.5.1, 7.9, 7.10.2, 7.12.3): result
type and formal argument types, given the object type. -/
def builtinMethod (t : Ty) (m : String) : Option (Ty × List Ty) :=
  let int := Ty.int
  match t with
  -- the triggered state of an event (15.5.3)
  | .event => if m == "triggered" then some (.bv 1 false false, []) else none
  | .string =>
    match m with
    | "len" => some (int, [])
    | "putc" => some (.void, [int, .atom .byte true])
    | "getc" => some (.atom .byte true, [int])
    | "toupper" | "tolower" => some (.string, [])
    | "compare" | "icompare" => some (int, [.string])
    | "substr" => some (.string, [int, int])
    | "atoi" | "atohex" | "atooct" | "atobin" => some (.atom .integer true, [])
    | "atoreal" => some (.real .real, [])
    | "itoa" | "hextoa" | "octtoa" | "bintoa" => some (.void, [.atom .integer true])
    | "realtoa" => some (.void, [.real .real])
    | _ => none
  | .enum .. =>
    match m with
    | "first" | "last" => some (t, [])
    | "next" | "prev" => some (t, [.atom .int false])
    | "num" => some (int, [])
    | "name" => some (.string, [])
    | _ => none
  | .unpacked e d =>
    let reduce := ["sum", "product", "and", "or", "xor"]
    if reduce.contains m then some (e, []) else
    let key := match d with
      | .assoc k => if k matches .void then int else k
      | _ => int
    -- locator methods without a `with` clause (7.12.1)
    if ["min", "max", "unique"].contains m then some (.unpacked e .queue, []) else
    if m == "unique_index" then some (.unpacked key .queue, []) else
    match d, m with
    -- ordering methods (7.12.2): not on associative arrays
    | .assoc _, "sort" | .assoc _, "rsort" | .assoc _, "reverse" | .assoc _, "shuffle" => none
    | _, "sort" | _, "rsort" | _, "reverse" | _, "shuffle" => some (.void, [])
    -- associative array traversal (7.9.4 - 7.9.7): the argument is a
    -- `ref` of the index type
    | .assoc _, "first" | .assoc _, "last" | .assoc _, "next" | .assoc _, "prev" =>
      some (int, [key])
    | .assoc _, "exists" => some (int, [key])
    | .assoc _, "delete" => some (.void, [key])
    | .dynamic, "size" | .queue, "size" | .assoc _, "size" | .assoc _, "num" => some (int, [])
    | .range _, "size" => some (int, [])
    | .dynamic, "delete" | .queue, "delete" => some (.void, [])
    | .queue, "push_back" | .queue, "push_front" => some (.void, [e])
    | .queue, "pop_back" | .queue, "pop_front" => some (e, [])
    | .queue, "insert" => some (.void, [int, e])
    | _, _ => none
  | _ => none

/-- Append `sub` to each `%m` (21.2.1.6) of the characters of a format
string; also returns the number of arguments that its format
specifications consume, as in `fmtString` of the simulator. -/
def scopeFormatString (sub : List Char) (cs : List Char) : List Char × Nat :=
  go cs.length cs
where
  go : Nat → List Char → List Char × Nat
  | 0, cs => (cs, 0)
  | _, [] => ([], 0)
  | k + 1, '%' :: rest =>
    let digits := rest.takeWhile fun c => c.isDigit || c == '.' || c == '-'
    match rest.drop digits.length with
    | [] => ('%' :: rest, 0)
    | c :: rest =>
      let (r, n) := go k rest
      let spec := '%' :: digits ++ [c]
      match c.toLower with
      | 'm' => (spec ++ sub ++ r, n)
      | '%' | 'l' => (spec ++ r, n)
      | _ => (spec ++ r, n + 1)
  | k + 1, c :: rest =>
    let (r, n) := go k rest
    (c :: r, n)

/-- The arguments of a display task, in which `%m` also gives the names
`path` of the subroutine and the named blocks of the call (21.2.1.6; the
simulator prints the name of the design element for `%m`).  `skip`
arguments are not format strings: those in front of the format string,
and those that a format specification consumes, e.g., the second one of
`$display("%s", "%m")`. -/
def scopeFormatArgs {α : Type} (path : String) (skip : Nat) : List (Expr α) → List (Expr α)
  | [] => []
  | a :: rest =>
    match skip, a with
    | k + 1, _ => a :: scopeFormatArgs path k rest
    | 0, .lit p (.str s) =>
      -- `%` in an escaped identifier is not a format specification
      let sub := ("." ++ path.replace "%" "%%").toList
      let (cs, n) := scopeFormatString sub s.toList
      .lit p (.str (String.ofList cs)) :: scopeFormatArgs path n rest
    | 0, _ => a :: scopeFormatArgs path 0 rest

/-- The number of arguments in front of the format string of a system
task or function that formats its arguments (21.2, 21.3); `none` for the
others. -/
def formatSkip? (n : String) : Option Nat :=
  let is (l : List String) : Bool := l.any fun t => [t, t ++ "b", t ++ "h", t ++ "o"].contains n
  if is ["$display", "$write", "$strobe", "$monitor"] then some 0
  else if ["$sformatf", "$psprintf", "$error", "$warning", "$info", "$fatal"].contains n then some 0
  else if is ["$fdisplay", "$fwrite", "$fstrobe", "$fmonitor", "$swrite"] || n == "$sformat" then
    some 1
  else none

/-- The arguments `as` of the system task or function `n` that is called
in the subroutine and the named blocks `path`, innermost first
(`Env.procPath`), see `scopeFormatArgs`. -/
def scopeFormats {α : Type} (n : String) (path : List String) (as : List (Expr α)) :
    List (Expr α) :=
  match path, formatSkip? n with
  | [], _ | _, none => as
  | _, some k => scopeFormatArgs (".".intercalate path.reverse) k as

end SV
