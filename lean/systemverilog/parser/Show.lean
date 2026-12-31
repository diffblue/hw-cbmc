/-
  Canonical, structure-only printing of parse trees (`svtype --show-parse`).

  The output is one S-expression per description; white space between
  tokens is not significant, but each module item and each statement
  starts on its own line, indented by its nesting depth.  Source positions
  are not printed.  Atoms that contain characters other than letters,
  digits and `_ $ ' . : + - * / % < > = ! ~ & | ^ ? #` are printed as
  quoted strings.  The vocabulary (see `parser/README.md`):

  * expressions: `(id x)`, `(id p::x)`, literals `(num 8'hff)`,
    `(num 12)`, `(num 'x)`, `(real 1.5e3)`, `(time 1ns)`, `(str "s")`,
    `(null)`; `(index a i)`, `(range a m l)`, `(+: a s w)`, `(-: a s w)`,
    `(. a f)`; unary `(u+ e)`, `(u- e)`, `(! e)`, `(~ e)`, `(u& e)`,
    `(u~& e)`, `(u| e)`, `(u~| e)`, `(u^ e)`, `(u~^ e)`; binary
    `(op l r)` with `op` the operator of Table 11-2 (`^~` is `~^`);
    `(?: c t e)`, `(inside e item...)`, `(concat e...)`, `(repl n e...)`,
    `(call f arg...)`, `(sys $f arg...)`, casts, patterns, `(pre++ e)`,
    `(post-- e)`, ...;
  * types: `(vec logic|bit|reg SIGN)`, `(atom int SIGN)`, `(real real)`,
    `(implicit SIGN)`, `string`, `(enum BASE (A) (B e)...)`,
    `(struct|union|tagged_union packed|_ SIGN (member TYPE NAME DIMS)...)`,
    `(named SCOPE NAME (params...))`; packed dimensions wrap the type:
    `(packed TYPE (r m l)...)`; SIGN is `signed`, `unsigned` or `_`;
  * declarators `(dcl NAME (udims ...) INIT)`, INIT `_` if absent;
  * statements and items: see the definitions below.
-/
import parser.Syntax
import parser.Doc

namespace SV
namespace Show

def isAtomChar (c : Char) : Bool :=
  c.isAlphanum || "_$'.:+-*/%<>=!~&|^?#".contains c

def escape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '\n' => "\\n" | '\t' => "\\t" | '"' => "\\\"" | '\\' => "\\\\"
    | c => if c.toNat < 32 then s!"\\{c.toNat}" else c.toString) ""

def str (s : String) : String := "\"" ++ escape s ++ "\""

/-- An atom: printed raw if it consists of atom characters only. -/
def atom (s : String) : String :=
  if !s.isEmpty && s.all isAtomChar then s else str s

def opt (o : Option String) : String := o.getD "_"

def sexp (head : String) (args : List String) : String :=
  "(" ++ String.intercalate " " (head :: args) ++ ")"

/-- The indentation of nesting depth `n`. -/
def ind (n : Nat) : Doc := .indent n

/-! ## Literals and operators -/

def stripZeros (s : String) : String :=
  let t := s.dropWhile (· == '0')
  if t.isEmpty then "0" else t.toString

def intLit (l : IntLit) : String :=
  if !l.based then stripZeros l.digits else
  let b := match l.base with | .dec => "d" | .bin => "b" | .oct => "o" | .hex => "h"
  let sz := match l.size with | some n => toString n | none => ""
  s!"{sz}'{if l.signed then "s" else ""}{b}{l.digits.toLower}"

def literal : Literal → String
  | .int l => sexp "num" [intLit l]
  | .real t => sexp "real" [atom (t.toLower.replace "_" "")]
  | .time t => sexp "time" [atom (t.replace "_" "")]
  | .unbased c => sexp "num" [atom s!"'{c.toLower}"]
  | .str s => sexp "str" [str s]
  | .null => "(null)"

def unOp : UnOp → String
  | .plus => "u+" | .minus => "u-" | .lnot => "!" | .bnot => "~" | .redAnd => "u&"
  | .redNand => "u~&" | .redOr => "u|" | .redNor => "u~|" | .redXor => "u^" | .redXnor => "u~^"

def binOp : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "**"
  | .eq => "==" | .neq => "!=" | .caseEq => "===" | .caseNeq => "!==" | .wildEq => "==?"
  | .wildNeq => "!=?" | .land => "&&" | .lor => "||" | .implies => "->" | .equiv => "<->"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .band => "&" | .bor => "|"
  | .bxor => "^" | .bxnor => "~^" | .shl => "<<" | .shr => ">>" | .ashl => "<<<"
  | .ashr => ">>>"

def assignOp : AssignOp → String
  | .eq => "=" | .add => "+=" | .sub => "-=" | .mul => "*=" | .div => "/=" | .mod => "%="
  | .band => "&=" | .bor => "|=" | .bxor => "^=" | .shl => "<<=" | .shr => ">>="
  | .ashl => "<<<=" | .ashr => ">>>="

def signing : Option Signing → String
  | some .signed => "signed" | some .unsigned => "unsigned" | none => "_"

def vecKind : VecKind → String
  | .bit => "bit" | .logic => "logic" | .reg => "reg"

def atomKind : AtomKind → String
  | .byte => "byte" | .shortint => "shortint" | .int => "int"
  | .longint => "longint" | .integer => "integer" | .time => "time"

def realKind : RealKind → String
  | .shortreal => "shortreal" | .real => "real" | .realtime => "realtime"

/-- A `simple_type`; integer atoms and vectors without a signing. -/
def simpleType : SimpleType → String
  | .vec k => sexp "vec" [vecKind k, "_"]
  | .atom k => sexp "atom" [atomKind k, "_"]
  | .real k => sexp "real" [realKind k]
  | .string => "string"

def scopedName (s : Option String) (n : String) : String :=
  atom ((s.map fun s => if s.endsWith "." then s else s ++ "::").getD "" ++ n)

/-! ## Expressions -/

def expr : Expr α → String
  | .lit _ l => literal l
  | .ident _ s n => sexp "id" [scopedName s n]
  | .select _ b i => sexp "index" [expr b, expr i]
  | .range _ b m l => sexp "range" [expr b, expr m, expr l]
  | .indexed _ b s u w => sexp (if u then "+:" else "-:") [expr b, expr s, expr w]
  | .member _ b f => sexp "." [expr b, atom f]
  | .unary _ op e => sexp (unOp op) [expr e]
  | .binary _ op l r => sexp (binOp op) [expr l, expr r]
  | .cond _ c t e => sexp "?:" [expr c, expr t, expr e]
  | .inside _ e set => sexp "inside" (expr e :: set.map expr)
  | .concat _ es => sexp "concat" (es.map expr)
  | .repl _ n es => sexp "repl" (expr n :: es.map expr)
  | .call _ s n as => sexp "call" (scopedName s n :: as.map expr)
  | .sysCall _ n as => sexp "sys" (atom n :: as.map expr)
  | .castSimple _ t e => sexp "cast" [simpleType t, expr e]
  | .castPrimary _ t e => sexp "cast" [expr t, expr e]
  | .castSign _ s e => sexp "cast" [signing (some s), expr e]
  | .castConst _ e => sexp "cast" ["const", expr e]
  | .newCopy _ e => sexp "new_copy" [expr e]
  | .pattern _ items => sexp "pattern" (items.map expr)
  | .keyMember _ n e => sexp "key" [atom n, expr e]
  | .keyDefault _ e => sexp "key" ["default", expr e]
  | .keyIndex _ k e => sexp "key_index" [expr k, expr e]
  | .incDec _ op e =>
    sexp (match op with
      | .preInc => "pre++" | .preDec => "pre--" | .postInc => "post++" | .postDec => "post--")
      [expr e]
  | .assign _ op l r => sexp "assign_expr" [assignOp op, expr l, expr r]
  | .rangeItem _ lo hi => sexp "range_item" [expr lo, expr hi]
  | .dollar _ => "$"
  | .typeArg _ t => sexp "type" [simpleType t]
  | .methodCall _ o n as => sexp "method" (expr o :: atom n :: as.map expr)
  | .newObj _ c as => sexp "new" (opt c :: as.map expr)
  | .newArray _ n i => sexp "new[]" (expr n :: i.map expr)
  | .empty _ => "_"
  | .uconcat _ es => sexp "uconcat" (es.map expr)
  | .stream _ l sl es => sexp (if l then "stream<<" else "stream>>") (expr sl :: es.map expr)
  | .tagged _ m x => sexp "tagged" [atom m, expr x]
  | .withCall _ o n "{}" w =>
    match ConstraintItem.decodeBlock? w with
    | some (ids, _) =>
      -- the items are shown from their encoding, as `constraint` shows
      -- their decoding
      sexp "with" [expr o, atom n, sexp "constraint_block"
        ((match ids with | some ids => sexp "ids" (ids.map atom) | none => "_") ::
          match w with | .call _ _ _ (_ :: cs) => cs.map encConstraint | _ => [])]
    | none => sexp "with" [expr o, atom n, atom "{}", expr w]
  | .withCall _ o n i w => sexp "with" [expr o, atom n, atom i, expr w]
  | .patVar _ n => sexp "pvar" [atom n]
  | .patWild _ => "(pwild)"
  | .matchPat _ e p => sexp "matches" [expr e, expr p]
  | .guarded _ l r => sexp "&&&" [expr l, expr r]

termination_by e => sizeOf e
where
  /-- `constraint c` for the constraint item `c` that `e` encodes
  (`ConstraintItem.decode? e = some c`). -/
  encConstraint : Expr α → String
    | .call _ none "constraint soft" (e :: d) => sexp "soft" [encExprDist e d]
    | .call _ none "constraint expr" (e :: d) => encExprDist e d
    | .call _ none "constraint unique" es => sexp "unique" (es.map expr)
    | .call _ none "constraint implies" (c :: b) => sexp "c_implies" (expr c :: b.map encConstraint)
    | .call _ none "constraint if" [c, .concat _ t] =>
      sexp "c_if" [expr c, sexp "set" (t.map encConstraint), "_"]
    | .call _ none "constraint if" [c, .concat _ t, .concat _ e] =>
      sexp "c_if" [expr c, sexp "set" (t.map encConstraint), sexp "set" (e.map encConstraint)]
    | .call _ none "constraint foreach" (arr :: .concat _ vs :: b) =>
      sexp "c_foreach" (expr arr :: sexp "vars" (vs.map fun
        | .ident _ none v => opt (some (atom v))
        | _ => opt none) :: b.map encConstraint)
    | .call _ none "constraint disable soft" [e] => sexp "disable_soft" [expr e]
    | .call _ none "constraint solve" [.concat _ b, .concat _ f] =>
      sexp "solve" [sexp "set" (b.map expr), sexp "set" (f.map expr)]
    | _ => ""
  termination_by e => sizeOf e
  /-- The `.expr` item with expression `e` and the encoded `dist` list `d`. -/
  encExprDist (e : Expr α) : List (Expr α) → String
    | [] => expr e
    | [.concat _ is] => sexp "dist" (expr e :: is.map encDist)
    | _ => ""
  termination_by d => sizeOf e + sizeOf d
  /-- A `dist` item from its encoding (`ConstraintItem.decodeDist?`). -/
  encDist : Expr α → String
    | .call _ none "dist item" [r] => sexp "item" [expr r]
    | .call _ none "dist :=" [r, w] => sexp ":=" [expr r, expr w]
    | .call _ none "dist :/" [r, w] => sexp ":/" [expr r, expr w]
    | .call _ none "dist default" [w] => sexp "default" [expr w]
    | _ => ""
  termination_by x => sizeOf x

/-- A constraint item (A.1.10): `e`, `(soft e)`, `(dist e item...)` with
items `(item r)`, `(:= r w)`, `(:/ r w)`, `(default w)`; `(unique e...)`,
`(c_implies c item...)`, `(c_if c (set item...) (set item...)|_)`,
`(c_foreach arr (vars x|_...) item...)`, `(disable_soft e)`,
`(solve (e...) (e...))`. -/
def constraint : ConstraintItem α → String
  | .expr s e d =>
    let b := match d with
      | none => expr e
      | some is => sexp "dist" (expr e :: is.map fun di =>
        match di.range, di.weight with
        | some r, none => sexp "item" [expr r]
        | some r, some (pv, w) => sexp (if pv then ":=" else ":/") [expr r, expr w]
        | none, some (_, w) => sexp "default" [expr w]
        | none, none => "(default)")
    if s then sexp "soft" [b] else b
  | .unique es => sexp "unique" (es.map expr)
  | .implies c b => sexp "c_implies" (expr c :: b.map constraint)
  | .ifElse c t e =>
    sexp "c_if" [expr c, sexp "set" (t.map constraint),
      match e with | some e => sexp "set" (e.map constraint) | none => "_"]
  | .foreach a vs b =>
    sexp "c_foreach" (expr a :: sexp "vars" (vs.map fun v => opt (v.map atom)) :: b.map constraint)
  | .disableSoft e => sexp "disable_soft" [expr e]
  | .solve b f => sexp "solve" [sexp "set" (b.map expr), sexp "set" (f.map expr)]

def optExpr : Option (Expr α) → String
  | some e => expr e
  | none => "_"

/-- The values of a `delay2`/`delay3`: `_`, `e`, or `(delays e...)`. -/
def delays : List (Expr α) → String
  | [] => "_"
  | [e] => expr e
  | es => sexp "delays" (es.map expr)

/-! ## Types and declarations -/

/-- Wrap a type in its shown packed dimensions. -/
def packedS (t : String) : List String → String
  | [] => t
  | ds => sexp "packed" (t :: ds)

def structKind : StructKind → String
  | .struct => "struct" | .union => "union" | .taggedUnion => "tagged_union"

mutual
def dim : Dim α → String
  | .range m l => sexp "r" [expr m, expr l]
  | .size n => sexp "size" [expr n]
  | .unsized => "(unsized)"
  | .queue b => sexp "queue" [optExpr b]
  | .assoc k => sexp "assoc" [optExpr k]
  | .assocType t => sexp "assoc" [dataType t]
termination_by d => sizeOf d

def dataType : DataType α → String
  | .vec k s ds => packedS (sexp "vec" [vecKind k, signing s]) (ds.attach.map fun ⟨x, _⟩ => dim x)
  | .atom k s => sexp "atom" [atomKind k, signing s]
  | .real k => sexp "real" [realKind k]
  | .string => "string"
  | .event => "event"
  | .chandle => "chandle"
  | .void => "void"
  | .implicit s ds => packedS (sexp "implicit" [signing s]) (ds.attach.map fun ⟨x, _⟩ => dim x)
  | .enum b items ds =>
    let t := sexp "enum" ((match b with | some t => dataType t | none => "_") ::
      items.map fun | .mk n v => sexp (atom n) (match v with | some e => [expr e] | none => []))
    packedS t (ds.attach.map fun ⟨x, _⟩ => dim x)
  | .struct k p s ms ds =>
    let t := sexp (structKind k) ((if p then "packed" else "_") :: signing s ::
      ms.attach.map fun ⟨x, _⟩ => member x)
    packedS t (ds.attach.map fun ⟨x, _⟩ => dim x)
  | .named s n ps ds =>
    let t := sexp "named" [scopedName s n, sexp "params" (ps.attach.map fun ⟨x, _⟩ => paramConn x)]
    packedS t (ds.attach.map fun ⟨x, _⟩ => dim x)
  | .typeOf e => sexp "type_of" [expr e]
  | .virtualIntf i ps mp =>
    sexp "virtual" [atom i, sexp "params" (ps.attach.map fun ⟨x, _⟩ => paramConn x), opt mp]
termination_by t => sizeOf t

def member : StructMember α → String
  | .mk t n u d =>
    let ds := match d with
      | some e => [expr e]
      | none => []
    sexp "member" ([dataType t, atom n, sexp "udims" (u.attach.map fun ⟨x, _⟩ => dim x)] ++ ds)
termination_by m => sizeOf m

def paramConn : ParamConn α → String
  | .ordered e => sexp "o" [expr e]
  | .orderedType t => sexp "o" [sexp "type" [dataType t]]
  | .named n e => sexp "n" [atom n, optExpr e]
  | .namedType n t => sexp "n" [atom n, sexp "type" [dataType t]]
termination_by c => sizeOf c
end

def dims (ds : List (Dim α)) : String := sexp "udims" (ds.map dim)

/-- Wrap a type in its packed dimensions. -/
def packed (t : String) : List (Dim α) → String
  | [] => t
  | ds => sexp "packed" (t :: ds.map dim)

def declarator (d : Declarator α) : String :=
  sexp "dcl" [atom d.name, dims d.udims, optExpr d.init]

def netType : NetType → String
  | .supply0 => "supply0" | .supply1 => "supply1" | .tri => "tri" | .triand => "triand"
  | .trior => "trior" | .trireg => "trireg" | .tri0 => "tri0" | .tri1 => "tri1"
  | .uwire => "uwire" | .wire => "wire" | .wand => "wand" | .wor => "wor"
  | .user s n => sexp "nettype" [atom ((s.map (· ++ "::")).getD "" ++ n)]
  | .interconnect => "interconnect"

def dir : Dir → String
  | .input => "input" | .output => "output" | .inout => "inout" | .ref => "ref"

/-- A `drive_strength` or `charge_strength` (A.2.2.2): `_` for the
default `(strong0, strong1)`, `(strength S0 S1)` with the strength of the
value 0 first, or `(charge small|medium|large)`. -/
def strength (st : Strength) : String :=
  if st.isDefault then "_" else
  match st.charge with
  | some c => sexp "charge" [atom c]
  | none => sexp "strength" [st.s0.text ++ "0", st.s1.text ++ "1"]

/-- A `tf_port_item` (A.2.7): `(tfport DIR T dcl)`, DIR `const_ref` for
`const ref` (13.5.2). -/
def tfPort (p : TfPort α) : String :=
  sexp "tfport" [(if p.isConst then "const_" else "") ++ dir p.dir, dataType p.dt, declarator p.d]

def lifetime : Option Lifetime → String
  | some .static => "static" | some .automatic => "automatic" | none => "_"

def decl : Decl α → String
  | .var c l t ds => sexp "var" ((if c then "const" else "_") :: lifetime l :: dataType t :: ds.map declarator)
  | .net nt st t d ds =>
    sexp "net" (netType nt :: strength st :: dataType t :: delays d :: ds.map declarator)
  | .param l t ds => sexp "param" ((if l then "local" else "_") :: dataType t :: ds.map declarator)
  | .typeParam l n d _ =>
    sexp "type_param" [if l then "local" else "_", atom n,
      match d with | some t => dataType t | none => "_"]
  | .typedef t n u _ => sexp "typedef" [dataType t, atom n, dims u]
  | .import p i => sexp "import" [atom p, atom (i.getD "*")]
  | .genvar ns => sexp "genvar" (ns.map atom)
  | .forwardType n _ => sexp "typedef_forward" [atom n]
  | .nettype t n r _ =>
    sexp "nettype" [dataType t, atom n,
      match r with | some (s, f) => atom ((s.map (· ++ "::")).getD "" ++ f) | none => "_"]
  | .letDecl _ n ps b =>
    sexp "let" [atom n, sexp "ports" (ps.map fun p =>
      sexp "let_port" [match p.dt with | some t => dataType t | none => "_", atom p.name,
        optExpr p.dflt]), expr b]

/-! ## Statements -/

def edge : Option Edge → String
  | some .posedge => "posedge" | some .negedge => "negedge" | some .edge => "edge" | none => "_"

def timing : Timing α → String
  | .delay e => sexp "#" [expr e]
  | .star => "(@*)"
  | .event evs => sexp "@" (evs.map fun ev =>
      sexp "ev" ([edge ev.edge, expr ev.e] ++ match ev.iff with | some c => [expr c] | none => []))
  | .repeat_ n ev => sexp "repeat_ctl" [expr n, timing ev]

def optTiming : Option (Timing α) → String
  | some t => timing t
  | none => "_"

def qualifier : Option Qualifier → String
  | some .unique => "unique" | some .unique0 => "unique0" | some .priority => "priority"
  | none => "_"

def assertKind : AssertKind → String
  | .assert => "assert" | .assume => "assume" | .cover => "cover"
  | .coverSeq => "cover_sequence" | .restrict => "restrict" | .expect => "expect"

def srange (r : SRange α) : String :=
  match r.hi with
  | none => sexp "sr" [expr r.lo]
  | some none => sexp "sr" [expr r.lo, "$"]
  | some (some h) => sexp "sr" [expr r.lo, expr h]

def optSRange : Option (SRange α) → String
  | some r => srange r
  | none => "_"

def sva : Sva α → String
  | .bool e => expr e
  | .inst _ n as => sexp "sva_inst" (atom n :: as.map sva)
  | .delay l r s => sexp "##" [match l with | some l => sva l | none => "_", srange r, sva s]
  | .rep k s r =>
    sexp (match k with | .consecutive => "[*]" | .goto => "[->]" | .nonconsecutive => "[=]")
      [sva s, srange r]
  | .and_ l r => sexp "and" [sva l, sva r]
  | .or_ l r => sexp "or" [sva l, sva r]
  | .intersect l r => sexp "intersect" [sva l, sva r]
  | .within l r => sexp "within" [sva l, sva r]
  | .throughout c s => sexp "throughout" [sva c, sva s]
  | .firstMatch s => sexp "first_match" [sva s]
  | .clocked t s => sexp "clocked" [timing t, sva s]
  | .strong s => sexp "strong" [sva s]
  | .weak s => sexp "weak" [sva s]
  | .not_ p => sexp "not" [sva p]
  | .implication o l r => sexp (if o then "|->" else "|=>") [sva l, sva r]
  | .followedBy o l r => sexp (if o then "#-#" else "#=#") [sva l, sva r]
  | .implies l r => sexp "implies" [sva l, sva r]
  | .iff l r => sexp "iff" [sva l, sva r]
  | .ifElse c t e => sexp "if" [expr c, sva t, match e with | some e => sva e | none => "_"]
  | .nexttime s n p => sexp (if s then "s_nexttime" else "nexttime") [optExpr n, sva p]
  | .always s r p => sexp (if s then "s_always" else "always") [optSRange r, sva p]
  | .eventually s r p => sexp (if s then "s_eventually" else "eventually") [optSRange r, sva p]
  | .until s o l r =>
    sexp s!"{if s then "s_" else ""}until{if o then "_with" else ""}" [sva l, sva r]
  | .abort a s c p =>
    sexp s!"{if s then "sync_" else ""}{if a then "accept_on" else "reject_on"}" [expr c, sva p]
  | .matchItems s is => sexp "match_items" (sva s :: is.map expr)
  | .locals ds s => sexp "sva_locals" (ds.map decl ++ [sva s])

/-- A node whose last arguments are nested lines (statements or items). -/
def block (n : Nat) (head : String) (args : List String) (kids : List Doc) : Doc :=
  .cat (ind n :: .text ("(" ++ String.intercalate " " (head :: args)) ::
    kids.flatMap (fun k => [.text "\n", k]) ++ [.text ")"])

mutual
/-- A statement at indentation `n`. -/
def stmt (n : Nat) : Stmt α → Doc
  | .null => ind n ++ "(null)"
  | .blocking l op c r =>
    ind n ++ sexp (assignOp op) ([expr l, expr r] ++ match c with | some t => [timing t] | none => [])
  | .nonblocking l c r =>
    ind n ++ sexp "nb<=" ([expr l, expr r] ++ match c with | some t => [timing t] | none => [])
  | .expr e v => ind n ++ sexp (if v then "void" else "do") [expr e]
  | .ifStmt q c t e =>
    block n "if" [qualifier q, expr c] ([stmt (n + 1) t] ++
      match e with | some e => [stmt (n + 1) e] | none => [ind (n + 1) ++ "_"])
  | .caseStmt q k ins e items =>
    let kw := match k with | .case => "case" | .casez => "casez" | .casex => "casex"
    block n kw [qualifier q, if ins then "inside" else "_", expr e]
      (items.attach.map fun ⟨i, _⟩ => caseItem n i)
  | .block nm par ds body =>
    let (kw, j) := match par with
      | none => ("begin", [])
      | some .join => ("fork", ["join"]) | some .join_any => ("fork", ["join_any"])
      | some .join_none => ("fork", ["join_none"])
    block n kw (j ++ [opt (nm.map atom)])
      (ds.map (fun d => ind (n + 1) ++ decl d) ++ body.attach.map fun ⟨s, _⟩ => stmt (n + 1) s)
  | .forLoop init c step body =>
    block n "for"
      [sexp "init" (init.map fun
        | .decl t d => sexp "decl" [dataType t, declarator d]
        | .assign l r => sexp "=" [expr l, expr r]),
       optExpr c, sexp "step" (step.map expr)]
      [stmt (n + 1) body]
  | .whileLoop c b => block n "while" [expr c] [stmt (n + 1) b]
  | .doWhile b c => block n "do_while" [expr c] [stmt (n + 1) b]
  | .repeatLoop k b => block n "repeat" [expr k] [stmt (n + 1) b]
  | .forever b => block n "forever" [] [stmt (n + 1) b]
  | .timed t b => block n "timed" [timing t] [stmt (n + 1) b]
  | .wait c b => block n "wait" [expr c] [stmt (n + 1) b]
  | .ret _ e => ind n ++ sexp "return" (match e with | some e => [expr e] | none => [])
  | .brk => ind n ++ "(break)"
  | .cont => ind n ++ "(continue)"
  | .disable nm => ind n ++ sexp "disable" [atom nm]
  | .waitFork => ind n ++ "(wait_fork)"
  | .disableFork => ind n ++ "(disable_fork)"
  | .trigger e => ind n ++ sexp "->" [expr e]
  | .ntrigger c e => ind n ++ sexp "->>" ((c.map fun t => [timing t]).getD [] ++ [expr e])
  | .assertion _ k d c p f =>
    block n (assertKind k) [if d.isDeferred then "deferred" else "immediate", expr c]
      [optStmt (n + 1) p, optStmt (n + 1) f]
  | .concurrent c => conc n c
  | .foreach a vs b =>
    block n "foreach" [expr a, sexp "vars" (vs.map opt)] [stmt (n + 1) b]
  | .procAssign k l r =>
    ind n ++ sexp (match k with
        | .assign => "proc_assign" | .deassign => "deassign" | .force => "force"
        | .release => "release")
      ([expr l] ++ match r with | some r => [expr r] | none => [])
  | .randcase items =>
    block n "randcase" [] (items.attach.map fun ⟨i, _⟩ => randcaseItem n i)
  | .randsequence top ps =>
    block n "randsequence" [opt top] (ps.attach.map fun ⟨p, _⟩ => rsProduction n p)
termination_by s => sizeOf s

/-- An item of a `case` statement at indentation `n + 1`. -/
def caseItem (n : Nat) : CaseItem α → Doc
  | .mk [] b => block (n + 1) "default" [] [stmt (n + 2) b]
  | .mk ls b => block (n + 1) "item" [sexp "labels" (ls.map expr)] [stmt (n + 2) b]
termination_by i => sizeOf i

/-- An item of a `randcase` statement at indentation `n + 1`. -/
def randcaseItem (n : Nat) : CaseItem α → Doc
  | .mk ls b => block (n + 1) "item" [sexp "weight" (ls.map expr)] [stmt (n + 2) b]
termination_by i => sizeOf i

/-- A production of a `randsequence` statement at indentation `n + 1`. -/
def rsProduction (n : Nat) : RsProduction α → Doc
  | .mk _ r nm ps rules =>
    block (n + 1) "production" [dataType r, atom nm, sexp "ports" (ps.map tfPort)]
      (rules.attach.map fun ⟨x, _⟩ => rsRule (n + 2) x)
termination_by p => sizeOf p

def rsRule (n : Nat) : RsRule α → Doc
  | .mk ps w c =>
    block n "rule" [optExpr w] (ps.attach.map (fun ⟨x, _⟩ => rsProd (n + 1) x) ++
      match c with | some s => [stmt (n + 1) s] | none => [])
  | .randJoin b is => block n "rand_join" [optExpr b] (is.attach.map fun ⟨x, _⟩ => rsProd (n + 1) x)
termination_by r => sizeOf r

def rsProd (n : Nat) : RsProd α → Doc
  | .item _ nm as => ind n ++ sexp "prod" (atom nm :: as.map expr)
  | .code s => stmt n s
  | .ifElse c t e =>
    block n "if" [expr c] ([rsProd (n + 1) t] ++ match e with | some e => [rsProd (n + 1) e] | none => [])
  | .rep k p => block n "repeat" [expr k] [rsProd (n + 1) p]
  | .case e is => block n "case" [expr e] (is.attach.map fun ⟨x, _⟩ => rsCaseItem n x)
termination_by p => sizeOf p

/-- An item of a `case` production at indentation `n + 1`. -/
def rsCaseItem (n : Nat) : List (Expr α) × RsProd α → Doc
  | (ls, p) => block (n + 1) "item" [sexp "labels" (ls.map expr)] [rsProd (n + 2) p]
termination_by x => sizeOf x

def optStmt (n : Nat) : Option (Stmt α) → Doc
  | some s => stmt n s
  | none => ind n ++ "_"
termination_by o => sizeOf o

def conc (n : Nat) : ConcAssert α → Doc
  | .mk _ k l clk dis p pa fa =>
    block n "concurrent" [assertKind k, opt (l.map atom), optTiming clk, optExpr dis, sva p]
      [optStmt (n + 1) pa, optStmt (n + 1) fa]
termination_by c => sizeOf c
end

/-! ## Items -/

def subroutine (n : Nat) (f : Subroutine α) : Doc :=
  block n (if f.isTask then "task" else "function")
    [lifetime f.lifetime, if f.isTask then "_" else dataType f.ret, atom f.name,
     sexp "ports" (f.ports.map tfPort)]
    (f.decls.map (fun d => ind (n + 1) ++ decl d) ++ f.body.map (stmt (n + 1)))

def portConn : PortConn α → String
  | .ordered e => sexp "o" [optExpr e]
  | .named p e => sexp "n" [atom p, optExpr e]
  | .namedImplicit p => sexp "n." [atom p]
  | .wildcard => "(.*)"

def gateInst (i : GateInst α) : String :=
  sexp "g" (opt (i.name.map atom) :: (match i.range with
    | some (m, l) => sexp "r" [expr m, expr l]
    | none => "_") :: i.terms.map expr)

def instance_ (i : Instance α) : String :=
  sexp "i" (atom i.name :: dims i.udims :: i.conns.map portConn)

def quals (q : Quals) : String :=
  sexp "quals" ((if q.isStatic then ["static"] else []) ++ (if q.isVirtual then ["virtual"] else []) ++
    (if q.isPure then ["pure"] else []) ++ (if q.isLocal then ["local"] else []) ++
    (if q.isProtected then ["protected"] else []) ++
    (if q.isRandc then ["randc"] else if q.isRand then ["rand"] else []))

/-! ## Covergroups (A.2.11) -/

def covOption (o : CovOption α) : String :=
  sexp (if o.isType then "type_option" else "option") [atom o.name, expr o.value]

def covIff : Option (Expr α) → String
  | some e => sexp "iff" [expr e]
  | none => "_"

def repKind : RepKind → String
  | .consecutive => "*" | .goto => "->" | .nonconsecutive => "="

def transItem (t : TransItem α) : String :=
  sexp "t" (t.items.map expr ++ match t.rep with
    | some (k, lo, hi) => [sexp "rep" [repKind k, expr lo, optExpr hi]]
    | none => [])

def binsRhs : BinsRhs α → String
  | .ranges items w =>
    sexp "ranges" (items.map expr ++ match w with | some e => [sexp "with" [expr e]] | none => [])
  | .cpWith cp w => sexp "cp_with" [atom cp, expr w]
  | .setExpr e => sexp "set" [expr e]
  | .trans sets => sexp "trans" (sets.map fun s => sexp "set" (s.map transItem))
  | .default => "default"
  | .defaultSeq => "default_sequence"

def covBins (b : CovBins α) : String :=
  sexp b.kind.text [if b.wildcard then "wildcard" else "_", atom b.name,
    match b.array with
    | none => "_"
    | some none => "(array)"
    | some (some n) => sexp "array" [expr n],
    binsRhs b.rhs, covIff b.iff]

def selectExpr : SelectExpr α → String
  | .binsof _ cp bin isect =>
    sexp "binsof" ([atom cp, opt (bin.map atom)] ++ match isect with
      | some rs => [sexp "intersect" (rs.map expr)]
      | none => [])
  | .not s => sexp "!" [selectExpr s]
  | .and l r => sexp "&&" [selectExpr l, selectExpr r]
  | .or l r => sexp "||" [selectExpr l, selectExpr r]
  | .withE _ s e m =>
    sexp "with" ([selectExpr s, expr e] ++ match m with | some m => [sexp "matches" [expr m]] | none => [])
  | .name _ n => sexp "cross_id" [atom n]
  | .setExpr _ e m =>
    sexp "cross_set" (expr e :: match m with | some m => [sexp "matches" [expr m]] | none => [])

/-- A covergroup declaration at indentation `n`. -/
def covergroup (n : Nat) (c : Covergroup α) : Doc :=
  let ports := match c.ports with
    | some ps => sexp "ports" (ps.map tfPort)
    | none => "_"
  let event := match c.event with
    | .none => "_"
    | .clocking t => timing t
    | .sample ps => sexp "with_sample" [sexp "ports" (ps.map tfPort)]
    | .block evs => sexp "@@" (evs.map fun ev => sexp (if ev.isBegin then "begin" else "end") [expr ev.name])
  block n "covergroup" [atom c.name, ports, event] (c.items.map fun
    | .option o => ind (n + 1) ++ covOption o
    | .point cp =>
      block (n + 1) "coverpoint"
        [match cp.dt with | some t => dataType t | none => "_", opt (cp.label.map atom),
         expr cp.e, covIff cp.iff]
        (cp.items.map fun
          | .option o => ind (n + 2) ++ covOption o
          | .bins b => ind (n + 2) ++ covBins b)
    | .cross x =>
      block (n + 1) "cross"
        [opt (x.label.map atom), sexp "items" (x.items.map fun (_, i) => atom i), covIff x.iff]
        (x.body.map fun
          | .option o => ind (n + 2) ++ covOption o
          | .bins b => ind (n + 2) ++ sexp b.kind.text [atom b.name, selectExpr b.sel, covIff b.iff]
          | .func f => subroutine (n + 2) f))

mutual
/-- A class declaration at indentation `n`. -/
def cls (n : Nat) (c : ClassDecl α) : Doc :=
  block n "class" [if c.isVirtual then "virtual" else "_", atom c.name,
      match c.base with
      | some (b, ps) => sexp "extends" (atom b :: sexp "params" (ps.map paramConn) :: c.baseArgs.map expr)
      | none => "_"]
    (c.params.map (fun d => ind (n + 1) ++ sexp "class_param" [decl d]) ++
     c.items.attach.map fun ⟨i, _⟩ => classItem n i)
termination_by sizeOf c
decreasing_by
  cases c
  rename_i h
  have := List.sizeOf_lt_of_mem h
  simp_wf
  simp only at this
  omega

/-- An item of a class declaration at indentation `n + 1`. -/
def classItem (n : Nat) : ClassItem α → Doc
  | .prop q d => ind (n + 1) ++ sexp "property" [quals q, decl d]
  | .method q f => block (n + 1) "method" [quals q] [subroutine (n + 2) f]
  | .proto q f => block (n + 1) "prototype" [quals q] [subroutine (n + 2) f]
  | .constraint q nm _ b =>
    ind (n + 1) ++ sexp "constraint" (quals q :: atom nm :: b.map constraint)
  | .cls c => cls (n + 1) c
  | .covergroup c => covergroup (n + 1) c
termination_by i => sizeOf i
end

mutual
def item (n : Nat) : Item α → Doc
  | .decl d => ind n ++ decl d
  | .portDecl d nt v t ds =>
    ind n ++ sexp "port_decl" (dir d :: opt (nt.map netType) :: (if v then "var" else "_") ::
      dataType t :: ds.map declarator)
  | .intfPortDecl _ i mp ds =>
    ind n ++ sexp "intf_port_decl" (atom (i ++ "." ++ mp) :: ds.map declarator)
  | .contAssign st d as =>
    ind n ++ sexp "assign" (strength st :: delays d :: as.map fun a => sexp "=" [expr a.lhs, expr a.rhs])
  | .initial s => block n "initial" [] [stmt (n + 1) s]
  | .final s => block n "final" [] [stmt (n + 1) s]
  | .always k s =>
    let kw := match k with
      | .always => "always" | .always_comb => "always_comb"
      | .always_latch => "always_latch" | .always_ff => "always_ff"
    block n kw [] [stmt (n + 1) s]
  | .subroutine f => subroutine n f
  | .inst _ m ps is =>
    ind n ++ sexp "inst" (atom m :: sexp "params" (ps.map paramConn) :: is.map instance_)
  | .genRegion is => block n "generate" [] (is.attach.map fun ⟨i, _⟩ => item (n + 1) i)
  | .genFor g v i c s b =>
    block n "gen_for" [if g then "genvar" else "_", atom v, expr i, expr c, expr s]
      [genBlock (n + 1) b]
  | .genIf c t e =>
    block n "gen_if" [expr c] [genBlock (n + 1) t,
      match e with | some e => genBlock (n + 1) e | none => ind (n + 1) ++ "_"]
  | .genCase e cs =>
    block n "gen_case" [expr e] (cs.attach.map fun ⟨i, _⟩ => genCaseItem n i)
  | .genBlock b => genBlock n b
  | .elabTask nm as => ind n ++ sexp "elab_task" (atom nm :: as.map expr)
  | .assertion l s => block n "assertion_item" [opt (l.map atom)] [stmt (n + 1) s]
  | .concurrent c => conc n c
  | .svaDecl d =>
    ind n ++ sexp (if d.isProperty then "property" else "sequence")
      [atom d.name, sexp "ports" (d.ports.map fun p =>
        sexp "sva_port" [match p.kind with
            | .untyped => "_" | .sequence => "sequence" | .property => "property"
            | .data t => dataType t,
          atom p.name, match p.dflt with | some x => sva x | none => "_"]),
       optExpr d.disableIff, sva d.body]
  | .defaultClocking t => ind n ++ sexp "default_clocking" [timing t]
  | .clocking _ nm g t sk sigs =>
    ind n ++ sexp (if g then "global_clocking" else "clocking") (opt nm :: timing t ::
      sexp "skews" (sk.map expr) :: sigs.map fun s =>
        sexp "clockvar" [dir s.dir, atom s.name, optExpr s.e, sexp "skews" (s.skews.map expr)])
  | .defaultDisable e => ind n ++ sexp "default_disable_iff" [expr e]
  | .dpiImport _ sp pr cn f =>
    ind n ++ sexp "dpi_import" [atom sp, opt pr, opt cn,
      atom (if f.isTask then "task" else "function"), dataType f.ret, atom f.name,
      sexp "ports" (f.ports.map tfPort)]
  | .dpiExport _ sp cn t nm =>
    ind n ++ sexp "dpi_export" [atom sp, opt cn, atom (if t then "task" else "function"), atom nm]
  | .pkgExport _ pk x => ind n ++ sexp "export" [atom (pk.getD "*"), atom (x.getD "*")]
  | .defparam _ as => ind n ++ sexp "defparam" (as.map fun (l, r) => sexp "=" [expr l, expr r])
  | .bind _ t ts m ps is =>
    ind n ++ sexp "bind" [expr t, opt (ts.map fun xs => sexp "instances" (xs.map expr)),
      sexp "inst" (atom m :: sexp "params" (ps.map paramConn) :: is.map instance_)]
  | .gate _ k st d is =>
    ind n ++ sexp "gate" (atom k :: strength st :: delays d :: is.map gateInst)
  | .udpInst _ u st d is =>
    ind n ++ sexp "udp_inst" (atom u :: strength st :: delays d :: is.map gateInst)
  | .timeunits _ u pr => ind n ++ sexp "timeunits" [opt u, opt pr]
  | .udp u =>
    ind n ++ sexp "primitive" (atom u.name :: sexp "ports" (u.ports.map atom) ::
      (if u.sequential then "reg" else "_") :: opt (u.init.map atom) ::
      u.rows.map fun (_, is, c, o) => sexp "row" (is.map atom ++ [opt (c.map atom), atom o]))
  | .modport nm ps is =>
    ind n ++ sexp "modport" [atom nm, sexp "ports" (ps.map fun (d, x) => sexp (dir d) [atom x]),
      sexp "import" (is.map atom)]
  | .classDecl c => cls n c
  | .covergroup c => covergroup n c
termination_by i => sizeOf i

def genBlock (n : Nat) : GenBlock α → Doc
  | .mk nm is => block n "gblock" [opt (nm.map atom)] (is.attach.map fun ⟨i, _⟩ => item (n + 1) i)
termination_by b => sizeOf b

/-- An item of a generate `case` at indentation `n + 1`. -/
def genCaseItem (n : Nat) : GenCaseItem α → Doc
  | .mk [] b => block (n + 1) "default" [] [genBlock (n + 2) b]
  | .mk ls b => block (n + 1) "item" [sexp "labels" (ls.map expr)] [genBlock (n + 2) b]
termination_by i => sizeOf i
end

def port (p : Port α) : String :=
  match p.intf with
  | some (i, mp) => sexp "intf_port" [opt (i.map atom), opt (mp.map atom), declarator p.d]
  | none =>
    match p.pexpr with
    | some e => sexp "port_expr" [if p.d.name.isEmpty then "_" else atom p.d.name, optExpr e]
    | none =>
      sexp "port" [opt (p.dir.map dir), opt (p.nt.map netType), if p.isVar then "var" else "_",
        match p.dt with | some t => dataType t | none => "_", declarator p.d]

def unitKind : UnitKind → String
  | .module => "module" | .interface => "interface" | .program => "program"

def module (m : Module α) : Doc :=
  block 0 (unitKind m.kind) [atom m.name]
    ([ind 1 ++ sexp "imports" (m.imports.map decl),
      ind 1 ++ sexp "params" (m.params.map decl),
      block 1 (if m.ansi then "ansi_ports" else "ports") [] (m.ports.map (fun p => ind 2 ++ port p))] ++
     m.items.map (item 1))

/-- The canonical form of a parse tree: one S-expression per description. -/
def source (src : SourceText α) : Doc :=
  Doc.cat (src.map fun d => (match d with
    | .module m => module m
    | .package p => block 0 "package" [atom p.name] (p.items.map (item 1))
    | .item i => block 0 "unit_item" [] [item 1 i]) ++ "\n")

end Show
end SV
