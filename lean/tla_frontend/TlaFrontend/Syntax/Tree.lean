/-
Module: Parse tree

The TLA+ parse tree, `src/tlalang/tla_parse_tree.h`, and its output in the
format of `ebmc --show-parse` (`tla_parse_tree.cpp`).  The constructors and
fields mirror the C++ one to one, so that the Lean parser can be compared
with the C++ parser by comparing their `--show-parse` output.
-/

namespace TlaFrontend

/-- `tla_nodet::kindt`, with the operand conventions of the C++. -/
inductive NodeKind where
  | ident        -- text = name; operands = arguments of Op(args)
  | number       -- text = decimal digits
  | string       -- text = value (unescaped)
  | at           -- @ in EXCEPT
  | infix        -- text = canonical operator; n >= 2 operands
  | pre          -- PREFIX: text = operator; one operand
  | post         -- POSTFIX: text = operator (', ^+, ^*, ^#); one operand
  | bullets      -- text = /\ or \/; bulleted list, operands = items
  | setEnum      -- {a, b, c}
  | setFilter    -- {x \in S : P}; operands = bound, P
  | setMap       -- {e : x \in S, ...}; operands = e, bounds...
  | bound        -- operands = pattern (IDENT or TUPLE of IDENTs), [set]
  | funConstr    -- [x \in S |-> e]; operands = e, bounds...
  | funSet       -- [S -> T]
  | record       -- [a |-> e, ...]; operands = FIELD nodes
  | recordSet    -- [a : S, ...]; operands = FIELD nodes
  | field        -- text = field name; one operand
  | except       -- [f EXCEPT ...]; operands = f, EXCEPT_UPDATEs
  | exceptUpdate -- operands = path elements..., value
  | exceptIndex  -- ![a] or ![a, b]; operands = index expressions
  | exceptField  -- !.a; text = field name
  | actionBox    -- [A]_v; operands = A, v
  | actionAngle  -- <<A>>_v; operands = A, v
  | tuple        -- <<a, b>>
  | ite          -- IF: operands = cond, then, else
  | case         -- operands = CASE_ARMs, optionally CASE_OTHER last
  | caseArm      -- operands = guard, value
  | caseOther    -- operands = value
  | letIn        -- LET: operands = body; definitions in `definitions`
  | quant        -- text = \E, \A, \EE, \AA; operands = bounds..., body
  | choose       -- operands = bound, body
  | funApply     -- f[a, b]; operands = f, args...
  | fieldAccess  -- r.a; text = field name; one operand
  | fairness     -- text = WF or SF; operands = subscript, action
  | instanceRef  -- not produced: M!Op(args) is an IDENT "M!Op"
  | lambda       -- LAMBDA x, y : e; unsupported
  deriving DecidableEq, Repr, Inhabited

/-- `kind_name` in `tla_parse_tree.cpp`. -/
def NodeKind.name : NodeKind → String
  | .ident => "ident"
  | .number => "number"
  | .string => "string"
  | .at => "at"
  | .infix => "infix"
  | .pre => "prefix"
  | .post => "postfix"
  | .bullets => "bullets"
  | .setEnum => "set-enum"
  | .setFilter => "set-filter"
  | .setMap => "set-map"
  | .bound => "bound"
  | .funConstr => "function"
  | .funSet => "function-set"
  | .record => "record"
  | .recordSet => "record-set"
  | .field => "field"
  | .except => "except"
  | .exceptUpdate => "update"
  | .exceptIndex => "index"
  | .exceptField => "dot"
  | .actionBox => "action-box"
  | .actionAngle => "action-angle"
  | .tuple => "tuple"
  | .ite => "if"
  | .case => "case"
  | .caseArm => "arm"
  | .caseOther => "other"
  | .letIn => "let"
  | .quant => "quant"
  | .choose => "choose"
  | .funApply => "apply"
  | .fieldAccess => "field-access"
  | .fairness => "fairness"
  | .instanceRef => "instance-ref"
  | .lambda => "lambda"

/-- `tla_definitiont::kindt`. -/
inductive DefKind where
  | operator -- Op(p, q) == body or a infix b == body
  | function -- f[x \in S] == body; bounds in `bounds`
  | inst     -- M == INSTANCE N WITH ...; no body
  deriving DecidableEq, Repr, Inhabited

mutual
/-- `tla_nodet`: a node of an expression.  `parenthesized` is true if the
expression was written in parentheses; `definitions` is only used by
`letIn`. -/
inductive Node where
  | mk (kind : NodeKind) (text : String) (operands : List Node)
      (line column : Nat) (parenthesized : Bool)
      (definitions : List Definition)

/-- `tla_definitiont`: an operator, function or instance definition.  `body`
has exactly one element, except for instances (none).  `instanceModule` and
`instanceSubstitutions` are only used by instances. -/
inductive Definition where
  | mk (kind : DefKind) (name : String) (parameters : List String)
      (bounds : List Node) (body : List Node) (isLocal : Bool)
      (line column : Nat) (instanceModule : String)
      (instanceSubstitutions : List (String × Node))
end

instance : Inhabited Node := ⟨.mk .ident "" [] 0 0 false []⟩

namespace Node
/-- The kind of a node. -/
def kind : Node → NodeKind | .mk k .. => k
/-- The text of a node. -/
def text : Node → String | .mk _ t .. => t
/-- The operands of a node. -/
def operands : Node → List Node | .mk _ _ o .. => o
/-- The line of a node. -/
def line : Node → Nat | .mk _ _ _ l .. => l
/-- The column of a node. -/
def column : Node → Nat | .mk _ _ _ _ c .. => c
/-- Whether a node was written in parentheses. -/
def parenthesized : Node → Bool | .mk _ _ _ _ _ p _ => p
/-- The LET definitions of a node. -/
def definitions : Node → List Definition | .mk _ _ _ _ _ _ d => d
/-- A node without operands and definitions, `node(kind, token, text)` in the
parser. -/
def leaf (kind : NodeKind) (text : String) (line column : Nat) : Node :=
  .mk kind text [] line column false []
end Node

namespace Definition
/-- The kind of a definition. -/
def kind : Definition → DefKind | .mk k .. => k
/-- The name of a definition. -/
def name : Definition → String | .mk _ n .. => n
/-- The parameters of an operator definition. -/
def parameters : Definition → List String | .mk _ _ p .. => p
/-- The bounds of a function definition. -/
def bounds : Definition → List Node | .mk _ _ _ b .. => b
/-- The body (one element, none for instances). -/
def body : Definition → List Node | .mk _ _ _ _ b .. => b
/-- Whether the definition is LOCAL. -/
def isLocal : Definition → Bool | .mk _ _ _ _ _ l .. => l
/-- The line of the definition. -/
def line : Definition → Nat | .mk _ _ _ _ _ _ l .. => l
/-- The column of the definition. -/
def column : Definition → Nat | .mk _ _ _ _ _ _ _ c .. => c
/-- The instantiated module of an instance. -/
def instanceModule : Definition → String | .mk _ _ _ _ _ _ _ _ m _ => m
/-- The WITH substitutions of an instance. -/
def instanceSubstitutions : Definition → List (String × Node)
  | .mk _ _ _ _ _ _ _ _ _ s => s
end Definition

/-- `tla_modulet::declarationt`: a CONSTANT or VARIABLE. -/
structure Declaration where
  name : String
  line : Nat
  column : Nat
  typeAnnotation : String := ""
  deriving Repr, Inhabited

/-- `tla_modulet::assumptiont`; `name` is empty for an unnamed ASSUME. -/
structure Assumption where
  name : String
  expr : Node
  line : Nat
  column : Nat
  deriving Inhabited

/-- `tla_modulet::instancet`: an unnamed INSTANCE. -/
structure Instance where
  module : String
  isLocal : Bool
  line : Nat
  column : Nat
  substitutions : List (String × Node)
  deriving Inhabited

/-- `tla_modulet`. -/
structure Module where
  name : String
  file : String
  line : Nat
  extends_ : List String := []
  constants : List Declaration := []
  variables : List Declaration := []
  definitions : List Definition := []
  assumptions : List Assumption := []
  instances : List Instance := []
  namedInstances : List Definition := []
  deriving Inhabited

/-! ## Output, as `ebmc --show-parse` -/

/-- `output_string` in `tla_parse_tree.cpp`, appended to `out`. -/
def quoteStringTo (out : String) (s : String) : String :=
  let out := s.foldl (fun acc ch =>
    if ch == '"' || ch == '\\' then acc.push '\\' |>.push ch
    else if ch == '\n' then acc ++ "\\n"
    else if ch == '\t' then acc ++ "\\t"
    else acc.push ch) (out.push '"')
  out.push '"'

/-- `output_string` in `tla_parse_tree.cpp`. -/
def quoteString (s : String) : String := quoteStringTo "" s

mutual
/-- `tla_nodet::output`, appended to `out` (the output is built in one
string, so that deep trees are printed in linear time). -/
def Node.renderTo (out : String) : Node → String
  | .mk .ident t [] .. => out ++ t
  | .mk .number t .. => out ++ t
  | .mk .string t .. => quoteStringTo out t
  | .mk k t ops _ _ _ defs =>
    let out := out ++ "(" ++ k.name ++ (if t.isEmpty then "" else " " ++ t)
    let out := Definition.renderListTo out defs
    (Node.renderListTo out ops).push ')'

/-- The operands, each preceded by a space. -/
def Node.renderListTo (out : String) : List Node → String
  | [] => out
  | n :: ns => Node.renderListTo (n.renderTo (out.push ' ')) ns

/-- The body of a definition (its first element), preceded by a space. -/
def Node.renderBodyTo (out : String) : List Node → String
  | [] => out
  | b :: _ => b.renderTo (out.push ' ')

/-- `tla_definitiont::output`, appended to `out`. -/
def Definition.renderTo (out : String) : Definition → String
  | .mk _ name params bounds body isLocal _ _ _ _ =>
    let out := out ++ "(def " ++ name ++ (if isLocal then " local" else "") ++
      (if params.isEmpty then "" else " (" ++ " ".intercalate params ++ ")")
    (Node.renderBodyTo (Node.renderListTo out bounds) body).push ')'

/-- The definitions, each preceded by a space. -/
def Definition.renderListTo (out : String) : List Definition → String
  | [] => out
  | d :: ds => Definition.renderListTo (d.renderTo (out.push ' ')) ds
end

/-- `tla_nodet::output`. -/
def Node.render (n : Node) : String := n.renderTo ""

/-- `tla_definitiont::output`. -/
def Definition.render (d : Definition) : String := d.renderTo ""

/-- The WITH substitutions, as ` (a <- e)` each, appended to `out`. -/
def renderSubstitutionsTo (out : String) : List (String × Node) → String
  | [] => out
  | (a, e) :: rest =>
    renderSubstitutionsTo ((e.renderTo (out ++ " (" ++ a ++ " <- ")).push ')') rest

/-- `tla_modulet::output`. -/
def Module.render (m : Module) : String := Id.run do
  let mut out := "MODULE " ++ m.name ++ "\n"
  for e in m.extends_ do
    out := out ++ "  EXTENDS " ++ e ++ "\n"
  for i in m.instances do
    out := out ++ "  INSTANCE " ++ i.module ++
      (if i.isLocal then " (local)" else "")
    out := (renderSubstitutionsTo out i.substitutions).push '\n'
  for i in m.namedInstances do
    out := out ++ "  " ++ i.name ++ " == INSTANCE " ++ i.instanceModule
    out := (renderSubstitutionsTo out i.instanceSubstitutions).push '\n'
  for c in m.constants do
    out := out ++ "  CONSTANT " ++ c.name ++ "\n"
  for v in m.variables do
    out := out ++ "  VARIABLE " ++ v.name ++
      (if v.typeAnnotation.isEmpty then "" else " @type: " ++ v.typeAnnotation) ++
      "\n"
  for a in m.assumptions do
    out := out ++ "  ASSUME " ++ (if a.name.isEmpty then "" else a.name ++ " == ")
    out := (a.expr.renderTo out).push '\n'
  for d in m.definitions do
    out := (d.renderTo (out ++ "  ")).push '\n'
  return out

end TlaFrontend
