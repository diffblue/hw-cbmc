/-
Module: Parse trees with locations

Prints a module in the format of `lean-tools/parsedump` (`parsedump.cpp`):
like `ebmc --show-parse`, but every node is printed as

    (kind@L:C[p] text defs... operands...)

(also identifiers, numbers and strings), where `p` is printed if the node
was parenthesized; definitions as `(def@L:C K name [local] (params) ...)`
with `K` the number of the definition kind; declarations, assumptions and
instances with `@L:C` after the keyword.
-/
import TlaFrontend.Syntax.Token
import TlaFrontend.Syntax.Tree

namespace TlaFrontend.TreeLoc

/-- `esc`: a string in double quotes with `"`, `\`, newline and tab
escaped. -/
def esc (out : String) (s : String) : String :=
  let out := s.foldl (fun acc ch =>
    if ch == '"' || ch == '\\' then acc.push '\\' |>.push ch
    else if ch == '\n' then acc ++ "\\n"
    else if ch == '\t' then acc ++ "\\t"
    else acc.push ch) (out.push '"')
  out.push '"'

/-- `int(d.kind)`. -/
def DefKind.num : DefKind → Nat
  | .operator => 0
  | .function => 1
  | .inst => 2

mutual
/-- `out_node`. -/
def node (out : String) : Node → String
  | .mk k t ops l c par defs =>
    let out := out ++ "(" ++ k.name ++ "@" ++ toString l ++ ":" ++ toString c ++
      (if par then "p" else "")
    let out := if t.isEmpty then out
      else if k == .string then esc (out.push ' ') t
      else out.push ' ' ++ t
    let out := defList out defs
    let out := nodeList out ops
    out.push ')'

/-- The operands, each preceded by a space. -/
def nodeList (out : String) : List Node → String
  | [] => out
  | n :: ns => nodeList (node (out.push ' ') n) ns

/-- `out_subst`. -/
def subst (out : String) : List (String × Node) → String
  | [] => out
  | (x, n) :: rest => subst ((node (out ++ " (" ++ x ++ " <- ") n).push ')') rest

/-- `out_def`. -/
def defn (out : String) : Definition → String
  | .mk k name params bounds body isLocal l c m s =>
    let out := out ++ "(def@" ++ toString l ++ ":" ++ toString c ++ " " ++
      toString (DefKind.num k) ++ " " ++ name ++
      (if isLocal then " local" else "") ++ " (" ++ " ".intercalate params ++ ")"
    let out := nodeList out bounds
    let out := nodeList out body
    let out := if k == .inst then subst (out ++ " INSTANCE " ++ m) s else out
    out.push ')'

/-- The definitions, each preceded by a space. -/
def defList (out : String) : List Definition → String
  | [] => out
  | d :: ds => defList (defn (out.push ' ') d) ds
end

/-- The module, as `parsedump` prints it. -/
def module (m : Module) : String :=
  let out := "MODULE@" ++ toString m.line ++ " " ++ m.name ++ "\n"
  let out := m.extends_.foldl (fun o e => o ++ "  EXTENDS " ++ e ++ "\n") out
  let out := m.instances.foldl (fun o i =>
    subst (o ++ "  INSTANCE@" ++ toString i.line ++ ":" ++ toString i.column ++
      " " ++ i.module ++ (if i.isLocal then " (local)" else ""))
      i.substitutions ++ "\n") out
  let out := m.namedInstances.foldl (fun o d => defn (o ++ "  ") d ++ "\n") out
  let out := m.constants.foldl (fun o c => o ++ "  CONSTANT@" ++ toString c.line ++
    ":" ++ toString c.column ++ " " ++ c.name ++ "\n") out
  let out := m.variables.foldl (fun o v => esc (o ++ "  VARIABLE@" ++
    toString v.line ++ ":" ++ toString v.column ++ " " ++ v.name ++ " ")
    v.typeAnnotation ++ "\n") out
  let out := m.assumptions.foldl (fun o a => node (o ++ "  ASSUME@" ++
    toString a.line ++ ":" ++ toString a.column ++ " " ++ a.name ++ " == ")
    a.expr ++ "\n") out
  m.definitions.foldl (fun o d => defn (o ++ "  ") d ++ "\n") out

/-- An error, as `parsedump` prints it. -/
def error (e : Error) : String :=
  "ERROR\t" ++ toString e.line ++ "\t" ++ toString e.column ++ "\t" ++
    toString e.exitCode ++ "\t" ++ e.message ++ "\n"

end TlaFrontend.TreeLoc
