/-
  Printing of type-annotated parse trees as an indented tree, as a
  document (`parser/Doc.lean`) that is written to the output piece by
  piece.

  Each expression node is printed as `<node> : <self type>`, followed by
  `⇒ <final type>` when the type at which it is evaluated (after context
  propagation, 11.8.2) differs from its self-determined type.
-/
import elaboration.Items

namespace SV
namespace Print

def escape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '\n' => "\\n" | '\t' => "\\t" | '"' => "\\\"" | '\\' => "\\\\"
    | c => if c.toNat < 32 then s!"\\{c.toNat}" else c.toString) ""

def IntLit.text (l : IntLit) : String :=
  if !l.based then l.digits else
  let b := match l.base with | .dec => "d" | .bin => "b" | .oct => "o" | .hex => "h"
  let sz := match l.size with | some n => toString n | none => ""
  s!"{sz}'{if l.signed then "s" else ""}{b}{l.digits}"

def Literal.text : Literal → String
  | .int l => IntLit.text l
  | .real t | .time t => t
  | .unbased c => s!"'{c}"
  | .str s => s!"\"{escape s}\""
  | .null => "null"

def _root_.SV.UnOp.text : UnOp → String
  | .plus => "+" | .minus => "-" | .lnot => "!" | .bnot => "~" | .redAnd => "&"
  | .redNand => "~&" | .redOr => "|" | .redNor => "~|" | .redXor => "^" | .redXnor => "~^"

def _root_.SV.BinOp.text : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "**"
  | .eq => "==" | .neq => "!=" | .caseEq => "===" | .caseNeq => "!==" | .wildEq => "==?"
  | .wildNeq => "!=?" | .land => "&&" | .lor => "||" | .implies => "->" | .equiv => "<->"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .band => "&" | .bor => "|"
  | .bxor => "^" | .bxnor => "~^" | .shl => "<<" | .shr => ">>" | .ashl => "<<<"
  | .ashr => ">>>"

def _root_.SV.AssignOp.text : AssignOp → String
  | .eq => "=" | .add => "+=" | .sub => "-=" | .mul => "*=" | .div => "/=" | .mod => "%="
  | .band => "&=" | .bor => "|=" | .bxor => "^=" | .shl => "<<=" | .shr => ">>="
  | .ashl => "<<<=" | .ashr => ">>>="

def _root_.SV.SimpleType.text (t : SimpleType) : String :=
  match t with
  | .vec .bit => "bit" | .vec .logic => "logic" | .vec .reg => "reg"
  | .atom k => k.name | .real k => k.name | .string => "string"

def displayTy : Ty → String
  | .cls k => s!"class {TC.classDisplayName k}"
  | t => t.toString

def ann (a : Ann) : String :=
  if a.self = a.final then s!" : {displayTy a.self}" else
    s!" : {displayTy a.self} ⇒ {displayTy a.final}"

def line (n : Nat) (s : String) : Doc := .cat [.indent n, .text s, .text "\n"]

def expr (n : Nat) (e : Expr Ann) : Doc :=
  let node := fun (s : String) (kids : Doc) => line n (s ++ ann e.ann) ++ kids
  match e with
  | .lit _ l => node s!"literal {Literal.text l}" Doc.nil
  | .ident _ s nm => node s!"ident {(s.map (· ++ "::")).getD ""}{nm}" Doc.nil
  | .select _ b i => node "select [i]" (expr (n + 1) b ++ expr (n + 1) i)
  | .range _ b m l => node "part-select [m:l]" (expr (n + 1) b ++ expr (n + 1) m ++ expr (n + 1) l)
  | .indexed _ b s u w => node s!"part-select [s{if u then "+" else "-"}:w]" (expr (n + 1) b ++ expr (n + 1) s ++ expr (n + 1) w)
  | .member _ b f => node s!"member .{f}" (expr (n + 1) b)
  | .unary _ op x => node s!"unary {op.text}" (expr (n + 1) x)
  | .binary _ op l r => node s!"binary {op.text}" (expr (n + 1) l ++ expr (n + 1) r)
  | .cond _ c t f => node "conditional ?:" (expr (n + 1) c ++ expr (n + 1) t ++ expr (n + 1) f)
  | .inside _ x set => node "inside" (expr (n + 1) x ++ (set.map (expr (n + 1))).joinDoc)
  | .concat _ es => node "concatenation" ((es.map (expr (n + 1))).joinDoc)
  | .repl _ k es => node "replication" (expr (n + 1) k ++ (es.map (expr (n + 1))).joinDoc)
  | .call _ s nm as => node s!"call {(s.map (· ++ "::")).getD ""}{nm}" ((as.map (expr (n + 1))).joinDoc)
  | .sysCall _ nm as => node s!"call {nm}" ((as.map (expr (n + 1))).joinDoc)
  | .castSimple _ t x => node s!"cast {t.text}'" (expr (n + 1) x)
  | .castPrimary _ t x => node "cast '" (expr (n + 1) t ++ expr (n + 1) x)
  | .castSign _ s x => node s!"cast {if s == .signed then "signed" else "unsigned"}'" (expr (n + 1) x)
  | .castConst _ x => node "cast const'" (expr (n + 1) x)
  | .newCopy _ x => node "shallow copy new" (expr (n + 1) x)
  | .pattern _ items => node "assignment pattern" ((items.map (expr (n + 1))).joinDoc)
  | .keyMember _ nm x => node s!"key {nm}" (expr (n + 1) x)
  | .keyDefault _ x => node "key default" (expr (n + 1) x)
  | .keyIndex _ k x => node "key [index]" (expr (n + 1) k ++ expr (n + 1) x)
  | .incDec _ op x =>
    let o := match op with
      | .preInc => "++ (prefix)" | .preDec => "-- (prefix)"
      | .postInc => "++ (postfix)" | .postDec => "-- (postfix)"
    node s!"increment/decrement {o}" (expr (n + 1) x)
  | .assign _ op l r => node s!"assignment {op.text}" (expr (n + 1) l ++ expr (n + 1) r)
  | .rangeItem _ lo hi => node "value range [lo:hi]" (expr (n + 1) lo ++ expr (n + 1) hi)
  | .dollar _ => node "$" Doc.nil
  | .typeArg _ t => node s!"type {t.text}" Doc.nil
  | .methodCall _ o nm as => node s!"method call .{nm}" (expr (n + 1) o ++ (as.map (expr (n + 1))).joinDoc)
  | .newObj _ c as => node s!"new{(c.map (" " ++ ·)).getD ""}" ((as.map (expr (n + 1))).joinDoc)
  | .newArray _ k i => node "new[]" (expr (n + 1) k ++ (i.map (expr (n + 1))).joinDoc)
  | .empty _ => node "omitted argument" Doc.nil
  | .uconcat _ es => node "unpacked array concatenation" ((es.map (expr (n + 1))).joinDoc)
  | .stream _ l sl es =>
    node s!"streaming concatenation {if l then "<<" else ">>"}" (expr (n + 1) sl ++ (es.map (expr (n + 1))).joinDoc)
  | .tagged _ m x => node s!"tagged {m}" (expr (n + 1) x)
  | .withCall _ o nm i w => node s!"method {nm} with iterator {i}" (expr (n + 1) o ++ expr (n + 1) w)
  | .patVar _ v => node s!"pattern variable .{v}" Doc.nil
  | .patWild _ => node "wildcard pattern .*" Doc.nil
  | .matchPat _ e p => node "matches" (expr (n + 1) e ++ expr (n + 1) p)
  | .guarded _ l r => node "&&&" (expr (n + 1) l ++ expr (n + 1) r)
decreasing_by all_goals sv_decreasing

def declarator (n : Nat) (kind : String) (d : Declarator Ann) : Doc :=
  line n s!"{kind} {d.name} : {d.ann.self}" ++
    match d.init with
    | some x => expr (n + 1) x
    | none => Doc.nil

def _root_.SV.NetType.text : NetType → String
  | .supply0 => "supply0" | .supply1 => "supply1" | .tri => "tri" | .triand => "triand"
  | .trior => "trior" | .trireg => "trireg" | .tri0 => "tri0" | .tri1 => "tri1"
  | .uwire => "uwire" | .wire => "wire" | .wand => "wand" | .wor => "wor"
  | .user s n => (s.map (· ++ "::")).getD "" ++ n
  | .interconnect => "interconnect"

def _root_.SV.Dir.text : Dir → String
  | .input => "input" | .output => "output" | .inout => "inout" | .ref => "ref"

def decl (n : Nat) (d : Decl Ann) : Doc :=
  match d with
  | .var c _ _ ds => (ds.map (declarator n (if c then "const var" else "var"))).joinDoc
  | .net nt st _ delay ds =>
    (if st.isDefault then Doc.nil else line n s!"strength {st.text}") ++
    (delay.map fun x => line n "delay" ++ expr (n + 1) x).joinDoc ++
    (ds.map (declarator n s!"net {nt.text}")).joinDoc
  | .param l _ ds => (ds.map (declarator n (if l then "localparam" else "parameter"))).joinDoc
  | .typeParam l nm _ a => line n s!"{if l then "localparam" else "parameter"} type {nm} = {a.self}"
  | .typedef _ nm _ a => line n s!"typedef {nm} = {a.self.describe}"
  | .import p i => line n s!"import {p}::{i.getD "*"}"
  | .genvar ns => line n s!"genvar {String.intercalate ", " ns}"
  | .forwardType nm _ => line n s!"typedef {nm} (forward)"
  | .nettype _ nm r a =>
    line n s!"nettype {nm} = {a.self.describe}{match r with
      | some (s, f) => s!" with {(s.map (· ++ "::")).getD ""}{f}" | none => ""}"
  | .letDecl _ nm ps _ => line n s!"let {nm}({String.intercalate ", " (ps.map (·.name))})"

def timing (n : Nat) (t : Timing Ann) : Doc :=
  match t with
  | .delay e => line n "delay #" ++ expr (n + 1) e
  | .star => line n "event @*"
  | .repeat_ k ev => line n "repeat" ++ expr (n + 1) k ++ timing (n + 1) ev
  | .event evs => line n "event @" ++ (evs.map fun ev =>
      let e := match ev.edge with
        | some .posedge => "posedge" | some .negedge => "negedge" | some .edge => "edge"
        | none => "any change"
      line (n + 1) e ++ expr (n + 2) ev.e ++
        match ev.iff with | some x => line (n + 2) "iff" ++ expr (n + 3) x | none => Doc.nil).joinDoc
decreasing_by all_goals sv_decreasing

def _root_.SV.AssertKind.text : AssertKind → String
  | .assert => "assert" | .assume => "assume" | .cover => "cover"
  | .coverSeq => "cover sequence" | .restrict => "restrict" | .expect => "expect"

def srange (r : SRange Ann) : String :=
  let v (e : Expr Ann) : String := match e with
    | .lit _ (.int l) => l.digits
    | _ => "e"
  match r.hi with
  | none => s!"[{v r.lo}]"
  | some none => s!"[{v r.lo}:$]"
  | some (some h) => s!"[{v r.lo}:{v h}]"

def sva (n : Nat) (p : Sva Ann) : Doc :=
  let rexprs (r : SRange Ann) : Doc :=
    expr (n + 1) r.lo ++ match r.hi with | some (some h) => expr (n + 1) h | _ => Doc.nil
  let kind := if p.isSeq then "sequence" else "property"
  match p with
  | .bool e => line n "boolean" ++ expr (n + 1) e
  | .inst _ nm as => line n s!"instance {nm}" ++ (as.map (sva (n + 1))).joinDoc
  | .delay l r s => line n s!"{kind} ##{srange r}" ++ (match l with | some l => sva (n + 1) l | none => Doc.nil) ++ rexprs r ++ sva (n + 1) s
  | .rep k s r =>
    let o := match k with | .consecutive => "*" | .goto => "->" | .nonconsecutive => "="
    line n s!"sequence repetition [{o}]{srange r}" ++ sva (n + 1) s ++ rexprs r
  | .and_ l r => line n s!"{kind} and" ++ sva (n + 1) l ++ sva (n + 1) r
  | .or_ l r => line n s!"{kind} or" ++ sva (n + 1) l ++ sva (n + 1) r
  | .intersect l r => line n "sequence intersect" ++ sva (n + 1) l ++ sva (n + 1) r
  | .within l r => line n "sequence within" ++ sva (n + 1) l ++ sva (n + 1) r
  | .throughout c s => line n "sequence throughout" ++ sva (n + 1) c ++ sva (n + 1) s
  | .firstMatch s => line n "sequence first_match" ++ sva (n + 1) s
  | .clocked t s => line n s!"clocked {kind}" ++ timing (n + 1) t ++ sva (n + 1) s
  | .strong s => line n "property strong" ++ sva (n + 1) s
  | .weak s => line n "property weak" ++ sva (n + 1) s
  | .not_ s => line n "property not" ++ sva (n + 1) s
  | .implication o l r => line n s!"property {if o then "|->" else "|=>"}" ++ sva (n + 1) l ++ sva (n + 1) r
  | .followedBy o l r => line n s!"property {if o then "#-#" else "#=#"}" ++ sva (n + 1) l ++ sva (n + 1) r
  | .implies l r => line n "property implies" ++ sva (n + 1) l ++ sva (n + 1) r
  | .iff l r => line n "property iff" ++ sva (n + 1) l ++ sva (n + 1) r
  | .ifElse c t e =>
    line n "property if" ++ expr (n + 1) c ++ sva (n + 1) t ++
      (match e with | some e => line n "else" ++ sva (n + 1) e | none => Doc.nil)
  | .nexttime st k q =>
    line n s!"property {if st then "s_" else ""}nexttime" ++
      (match k with | some k => expr (n + 1) k | none => Doc.nil) ++ sva (n + 1) q
  | .always st r q =>
    line n s!"property {if st then "s_" else ""}always{(r.map srange).getD ""}" ++ sva (n + 1) q
  | .eventually st r q =>
    line n s!"property {if st then "s_" else ""}eventually{(r.map srange).getD ""}" ++ sva (n + 1) q
  | .until st o l r =>
    line n s!"property {if st then "s_" else ""}until{if o then "_with" else ""}" ++ sva (n + 1) l ++ sva (n + 1) r
  | .abort a sy c q =>
    line n s!"property {if sy then "sync_" else ""}{if a then "accept_on" else "reject_on"}" ++
      expr (n + 1) c ++ sva (n + 1) q
  | .matchItems s is =>
    line n "sequence match items" ++ sva (n + 1) s ++ (is.map (expr (n + 1))).joinDoc
  | .locals ds s => line n s!"{kind} local variables" ++ (ds.map (decl (n + 1))).joinDoc ++ sva (n + 1) s
decreasing_by all_goals sv_decreasing

def Qualifier.text : Option Qualifier → String
  | some .unique => "unique " | some .unique0 => "unique0 " | some .priority => "priority "
  | none => ""

def stmt (n : Nat) (s : Stmt Ann) : Doc :=
  match s with
  | .null => line n "null statement"
  | .blocking l op ctl r =>
    line n s!"blocking assignment {op.text}" ++ expr (n + 1) l ++
      (match ctl with | some t => timing (n + 1) t | none => Doc.nil) ++ expr (n + 1) r
  | .nonblocking l ctl r =>
    line n "nonblocking assignment <=" ++ expr (n + 1) l ++
      (match ctl with | some t => timing (n + 1) t | none => Doc.nil) ++ expr (n + 1) r
  | .expr e v => line n (if v then "void' call statement" else "expression statement") ++ expr (n + 1) e
  | .ifStmt q c t e =>
    line n s!"{Qualifier.text q}if" ++ expr (n + 1) c ++ line (n + 1) "then" ++ stmt (n + 2) t ++
      match e with | some e => line (n + 1) "else" ++ stmt (n + 2) e | none => Doc.nil
  | .caseStmt q k ins e items =>
    let kw := match k with | .case => "case" | .casez => "casez" | .casex => "casex"
    line n s!"{Qualifier.text q}{kw}{if ins then " inside" else ""}" ++ expr (n + 1) e ++
      ((sized items).map fun
        | ⟨.mk [] b, _⟩ => line (n + 1) "default" ++ stmt (n + 2) b
        | ⟨.mk ls b, _⟩ => line (n + 1) "item" ++ (ls.map (expr (n + 2))).joinDoc ++ stmt (n + 2) b).joinDoc
  | .block nm par ds body =>
    let kw := match par with
      | none => "begin" | some .join => "fork-join" | some .join_any => "fork-join_any"
      | some .join_none => "fork-join_none"
    line n s!"{kw}{(nm.map (" : " ++ ·)).getD ""}" ++ (ds.map (decl (n + 1))).joinDoc ++
      (body.map (stmt (n + 1))).joinDoc
  | .forLoop init c step body =>
    line n "for" ++
      (init.map fun
        | .decl _ d => declarator (n + 1) "var" d
        | .assign l r => line (n + 1) "init =" ++ expr (n + 2) l ++ expr (n + 2) r).joinDoc ++
      (match c with | some c => line (n + 1) "condition" ++ expr (n + 2) c | none => Doc.nil) ++
      (step.map fun e => line (n + 1) "step" ++ expr (n + 2) e).joinDoc ++
      line (n + 1) "body" ++ stmt (n + 2) body
  | .whileLoop c b => line n "while" ++ expr (n + 1) c ++ stmt (n + 1) b
  | .doWhile b c => line n "do-while" ++ stmt (n + 1) b ++ expr (n + 1) c
  | .repeatLoop k b => line n "repeat" ++ expr (n + 1) k ++ stmt (n + 1) b
  | .forever b => line n "forever" ++ stmt (n + 1) b
  | .timed t b => line n "timing control" ++ timing (n + 1) t ++ stmt (n + 1) b
  | .wait c b => line n "wait" ++ expr (n + 1) c ++ stmt (n + 1) b
  | .ret _ e => line n "return" ++ (match e with | some e => expr (n + 1) e | none => Doc.nil)
  | .brk => line n "break"
  | .cont => line n "continue"
  | .disable nm => line n s!"disable {nm}"
  | .waitFork => line n "wait fork"
  | .disableFork => line n "disable fork"
  | .procAssign k l r =>
    let kw := match k with
      | .assign => "assign" | .deassign => "deassign" | .force => "force" | .release => "release"
    line n s!"procedural continuous assignment {kw}" ++ expr (n + 1) l ++
      (match r with | some r => expr (n + 1) r | none => Doc.nil)
  | .randcase items =>
    line n "randcase" ++ ((sized items).map fun
      | ⟨.mk ls b, _⟩ => line (n + 1) "weight" ++ (ls.map (expr (n + 2))).joinDoc ++ stmt (n + 2) b).joinDoc
  | .randsequence top ps =>
    line n s!"randsequence{(top.map (" " ++ ·)).getD ""}" ++ ((sized ps).map fun
      | ⟨.mk _ _ nm _ rules, _⟩ =>
        line (n + 1) s!"production {nm}" ++ ((sized rules).map fun ⟨r, _⟩ => rsRule (n + 2) r).joinDoc).joinDoc
  | .trigger e => line n "event trigger ->" ++ expr (n + 1) e
  | .ntrigger c e =>
    line n "nonblocking event trigger ->>" ++ ((c.map (timing (n + 1))).getD Doc.nil) ++ expr (n + 1) e
  | .foreach a vs b =>
    line n s!"foreach [{String.intercalate ", " (vs.map (·.getD ""))}]" ++ expr (n + 1) a ++ stmt (n + 1) b
  | .concurrent c => conc n c
  | .assertion _ k d c p f =>
    line n s!"{if d.isDeferred then "deferred" else "immediate"} {k.text}" ++ expr (n + 1) c ++
      (match p with | some p => line (n + 1) "pass" ++ stmt (n + 2) p | none => Doc.nil) ++
      (match f with | some f => line (n + 1) "fail" ++ stmt (n + 2) f | none => Doc.nil)
termination_by sizeOf s
decreasing_by all_goals sv_decreasing
where
  rsRule (n : Nat) : RsRule Ann → Doc
    | .mk ps w c =>
      line n "rule" ++ (match w with | some w => line (n + 1) "weight" ++ expr (n + 2) w | none => Doc.nil) ++
        (ps.map (rsProd (n + 1))).joinDoc ++
        (match c with | some c => line (n + 1) "weight code" ++ stmt (n + 2) c | none => Doc.nil)
    | .randJoin b is =>
      line n "rand join" ++ (match b with | some b => expr (n + 1) b | none => Doc.nil) ++
        (is.map (rsProd (n + 1))).joinDoc
  termination_by r => sizeOf r
  decreasing_by all_goals sv_decreasing
  rsProd (n : Nat) : RsProd Ann → Doc
    | .item _ nm as => line n s!"production item {nm}" ++ (as.map (expr (n + 1))).joinDoc
    | .code s => stmt n s
    | .ifElse c t e =>
      line n "if" ++ expr (n + 1) c ++ rsProd (n + 1) t ++
        (match e with | some e => rsProd (n + 1) e | none => Doc.nil)
    | .rep k p => line n "repeat" ++ expr (n + 1) k ++ rsProd (n + 1) p
    | .case e is =>
      line n "case" ++ expr (n + 1) e ++ ((sized is).map fun ⟨(ls, p), _⟩ =>
        line (n + 1) (if ls.isEmpty then "default" else "item") ++ (ls.map (expr (n + 2))).joinDoc ++
          rsProd (n + 2) p).joinDoc
  termination_by r => sizeOf r
  decreasing_by all_goals sv_decreasing
  conc (n : Nat) : ConcAssert Ann → Doc
    | .mk _ k l clk dis p pa fa =>
      line n s!"concurrent {k.text}{(l.map (" " ++ ·)).getD ""}" ++
        (match clk with | some t => line (n + 1) "clock" ++ timing (n + 2) t | none => Doc.nil) ++
        (match dis with | some x => line (n + 1) "disable iff" ++ expr (n + 2) x | none => Doc.nil) ++
        sva (n + 1) p ++
        (match pa with | some s => line (n + 1) "pass" ++ stmt (n + 2) s | none => Doc.nil) ++
        (match fa with | some s => line (n + 1) "fail" ++ stmt (n + 2) s | none => Doc.nil)
  termination_by c => sizeOf c
  decreasing_by all_goals sv_decreasing

def subroutine (n : Nat) (f : Subroutine Ann) : Doc :=
  line n s!"{if f.isTask then "task" else "function"} {f.name} : {f.ann.self}" ++
    (f.ports.map fun p => declarator (n + 1) s!"port {if p.isConst then "const " else ""}{p.dir.text}" p.d).joinDoc ++
    (f.decls.map (decl (n + 1))).joinDoc ++ (f.body.map (stmt (n + 1))).joinDoc

def portConn (n : Nat) : PortConn Ann → Doc
  | .ordered none => line n "port (unconnected)"
  | .ordered (some e) => line n "port" ++ expr (n + 1) e
  | .named p none => line n s!".{p}()"
  | .named p (some e) => line n s!".{p}" ++ expr (n + 1) e
  | .namedImplicit p => line n s!".{p} (implicit)"
  | .wildcard => line n ".*"

/-! ### Covergroups (Clause 19) -/

/-- A list of values and ranges of bins (`covergroup_range_list`). -/
def covRanges (n : Nat) (items : List (Expr Ann)) : Doc :=
  (items.map fun
    | .rangeItem _ lo hi =>
      let bound (x : Expr Ann) : Doc := match x with
        | .dollar _ => line (n + 1) "$"
        | x => expr (n + 1) x
      line n "range" ++ bound lo ++ bound hi
    | x => expr n x).joinDoc

def covOption (n : Nat) (o : CovOption Ann) : Doc :=
  line n s!"{if o.isType then "type_option" else "option"}.{o.name} =" ++ expr (n + 1) o.value

def covGuard (n : Nat) : Option (Expr Ann) → Doc
  | some e => line n "iff" ++ expr (n + 1) e
  | none => Doc.nil

def covBins (n : Nat) (b : CovBins Ann) : Doc :=
  let arr := match b.array with
    | none => ""
    | some none => " []"
    | some (some _) => " [n]"
  line n s!"{if b.wildcard then "wildcard " else ""}{b.kind.text} {b.name}{arr}" ++
    (match b.array with
     | some (some x) => line (n + 1) "number of bins" ++ expr (n + 2) x
     | _ => Doc.nil) ++
    (match b.rhs with
     | .ranges items w =>
       covRanges (n + 1) items ++
         (match w with | some x => line (n + 1) "with" ++ expr (n + 2) x | none => Doc.nil)
     | .cpWith cp w => line (n + 1) s!"{cp} with" ++ expr (n + 2) w
     | .setExpr e => line (n + 1) "set expression" ++ expr (n + 2) e
     | .trans sets =>
       (sets.map fun s =>
         line (n + 1) "transition" ++
           (s.map fun t =>
             line (n + 2) (match t.rep with
               | some (.consecutive, _, _) => "values [*]"
               | some (.goto, _, _) => "values [->]"
               | some (.nonconsecutive, _, _) => "values [=]"
               | none => "values") ++ covRanges (n + 3) t.items ++
             (match t.rep with
              | some (_, lo, hi) =>
                line (n + 3) "repetition" ++ expr (n + 4) lo ++
                  (match hi with | some h => expr (n + 4) h | none => Doc.nil)
              | none => Doc.nil)).joinDoc).joinDoc
     | .default => line (n + 1) "default"
     | .defaultSeq => line (n + 1) "default sequence") ++
    covGuard (n + 1) b.iff

def covSelect (n : Nat) : SelectExpr Ann → Doc
  | .binsof _ cp bin isect =>
    line n s!"binsof({cp}{(bin.map ("." ++ ·)).getD ""})" ++
      (match isect with
       | some rs => line (n + 1) "intersect" ++ covRanges (n + 2) rs
       | none => Doc.nil)
  | .not s => line n "!" ++ covSelect (n + 1) s
  | .and l r => line n "&&" ++ covSelect (n + 1) l ++ covSelect (n + 1) r
  | .or l r => line n "||" ++ covSelect (n + 1) l ++ covSelect (n + 1) r
  | .withE _ s e m =>
    line n "with" ++ covSelect (n + 1) s ++ expr (n + 1) e ++
      (match m with | some x => line (n + 1) "matches" ++ expr (n + 2) x | none => Doc.nil)
  | .name _ nm => line n s!"cross {nm}"
  | .setExpr _ e m =>
    line n "cross set expression" ++ expr (n + 1) e ++
      (match m with | some x => line (n + 1) "matches" ++ expr (n + 2) x | none => Doc.nil)

/-- A covergroup declaration (19.3). -/
def covergroup (n : Nat) (c : Covergroup Ann) : Doc :=
  let port (k : Nat) (p : TfPort Ann) : Doc :=
    declarator k s!"argument {p.dir.text}" p.d
  line n s!"covergroup {c.name} : {c.ann.self}" ++
    ((c.ports.getD []).map (port (n + 1))).joinDoc ++
    (match c.event with
     | .none => Doc.nil
     | .clocking t => line (n + 1) "coverage event" ++ timing (n + 2) t
     | .sample ps => line (n + 1) "with function sample" ++ (ps.map (port (n + 2))).joinDoc
     | .block evs =>
       line (n + 1) "block event" ++
         (evs.map fun ev =>
           let what := match ev.target with
             | .unresolved => ""
             | .block _ => " : named block"
             | .subr t _ => if t then " : task" else " : function"
             | .method c m none => s!" : method {TC.classDisplayName c}::{m}"
             | .method c m (some _) => s!" : method {m} through a handle of class {TC.classDisplayName c}"
           line (n + 2) s!"{if ev.isBegin then "begin" else "end"} {Show.expr ev.name}{what}" ++
             (match ev.target with
              | .method _ _ (some o) => expr (n + 3) o
              | _ => Doc.nil)).joinDoc) ++
    (c.items.map fun
      | .option o => covOption (n + 1) o
      | .point cp =>
        line (n + 1) s!"{if cp.implicit then "implicit " else ""}coverpoint {cp.name} : {cp.ann.self}" ++
          expr (n + 2) cp.e ++ covGuard (n + 2) cp.iff ++
          (cp.items.map fun
            | .option o => covOption (n + 2) o
            | .bins b => covBins (n + 2) b).joinDoc
      | .cross x =>
        line (n + 1) s!"cross {x.name} ({String.intercalate ", " (x.items.map (·.2))})" ++
          covGuard (n + 2) x.iff ++
          (x.body.map fun
            | .option o => covOption (n + 2) o
            | .bins b =>
              line (n + 2) s!"{b.kind.text} {b.name}" ++ covSelect (n + 3) b.sel ++
                covGuard (n + 3) b.iff
            | .func f => line (n + 2) s!"function {f.name}").joinDoc).joinDoc

def item (n : Nat) (it : Item Ann) : Doc :=
  match it with
  | .decl d => decl n d
  | .portDecl dir nt _ _ ds =>
    (ds.map (declarator n s!"port {dir.text}{(nt.map (" " ++ NetType.text ·)).getD ""}")).joinDoc
  | .intfPortDecl _ i mp ds =>
    (ds.map fun d => line n s!"interface port {d.name} : {i}.{mp}").joinDoc
  | .contAssign st delay as =>
    line n "continuous assignment" ++
      (if st.isDefault then Doc.nil else line (n + 1) s!"strength {st.text}") ++
      (delay.map fun x => line (n + 1) "delay" ++ expr (n + 2) x).joinDoc ++
      (as.map fun a => line (n + 1) "=" ++ expr (n + 2) a.lhs ++ expr (n + 2) a.rhs).joinDoc
  | .initial s => line n "initial" ++ stmt (n + 1) s
  | .final s => line n "final" ++ stmt (n + 1) s
  | .always k s =>
    let kw := match k with
      | .always => "always" | .always_comb => "always_comb"
      | .always_latch => "always_latch" | .always_ff => "always_ff"
    line n kw ++ stmt (n + 1) s
  | .subroutine f => subroutine n f
  | .inst _ m ps is =>
    (is.map fun i =>
      line n s!"instance {m} {i.name}" ++
        (ps.map fun
          | .ordered e => line (n + 1) "parameter" ++ expr (n + 2) e
          | .orderedType _ => line (n + 1) "parameter (type)"
          | .named p (some e) => line (n + 1) s!"parameter .{p}" ++ expr (n + 2) e
          | .named p none => line (n + 1) s!"parameter .{p}()"
          | .namedType p _ => line (n + 1) s!"parameter .{p} (type)").joinDoc ++
        (i.conns.map (portConn (n + 1))).joinDoc).joinDoc
  | .genRegion is => line n "generate" ++ (is.map (item (n + 1))).joinDoc
  | .genFor _ v i c s b =>
    line n s!"generate for {v}" ++ line (n + 1) "init" ++ expr (n + 2) i ++
      line (n + 1) "condition" ++ expr (n + 2) c ++ line (n + 1) "step" ++ expr (n + 2) s ++
      genBlock (n + 1) b
  | .genIf c t e =>
    line n "generate if" ++ expr (n + 1) c ++ genBlock (n + 1) t ++
      match e with | some e => line (n + 1) "else" ++ genBlock (n + 2) e | none => Doc.nil
  | .genCase e cs =>
    line n "generate case" ++ expr (n + 1) e ++
      ((sized cs).map fun
        | ⟨.mk [] b, _⟩ => line (n + 1) "default" ++ genBlock (n + 2) b
        | ⟨.mk ls b, _⟩ => line (n + 1) "item" ++ (ls.map (expr (n + 2))).joinDoc ++ genBlock (n + 2) b).joinDoc
  | .genBlock b => genBlock n b
  | .elabTask nm as => line n s!"elaboration task {nm}" ++ (as.map (expr (n + 1))).joinDoc
  | .assertion l s =>
    line n s!"assertion item{(l.map (" " ++ ·)).getD ""}" ++ stmt (n + 1) s
  | .concurrent c => stmt.conc n c
  | .svaDecl d =>
    line n s!"{if d.isProperty then "property" else "sequence"} {d.name}({String.intercalate ", " (d.ports.map (·.name))})" ++
      (match d.disableIff with | some x => line (n + 1) "disable iff" ++ expr (n + 2) x | none => Doc.nil) ++
      sva (n + 1) d.body
  | .defaultClocking t => line n "default clocking" ++ timing (n + 1) t
  | .clocking _ nm g t sk sigs =>
    line n s!"{if g then "global " else ""}clocking{(nm.map (" " ++ ·)).getD ""}" ++ timing (n + 1) t ++
      (sk.map fun x => line (n + 1) "default skew" ++ expr (n + 2) x).joinDoc ++
      (sigs.map fun s => line (n + 1) s!"clockvar {s.dir.text} {s.name}" ++
        (match s.e with | some x => expr (n + 2) x | none => Doc.nil) ++
        (s.skews.map fun x => line (n + 2) "skew" ++ expr (n + 3) x).joinDoc).joinDoc
  | .defaultDisable e => line n "default disable iff" ++ expr (n + 1) e
  | .dpiImport _ sp pr cn f =>
    line n s!"import \"{sp}\"{(pr.map (" " ++ ·)).getD ""} {if f.isTask then "task" else "function"} {f.name}{(cn.map (" (C name " ++ · ++ ")")).getD ""} : {f.ann.self}" ++
      (f.ports.map fun p => line (n + 1) s!"{p.dir.text} {p.d.name} : {p.d.ann.self}").joinDoc
  | .pkgExport _ pk x => line n s!"export {pk.getD "*"}::{x.getD "*"}"
  | .defparam _ as =>
    line n "defparam" ++
      (as.map fun (l, r) => line (n + 1) s!"{Show.expr l} =" ++ expr (n + 2) r).joinDoc
  | .bind _ t ts m _ is =>
    -- the instantiation is printed in the target scopes, as an instance
    line n s!"bind {Show.expr t}{match ts with
      | some xs => " : " ++ String.intercalate ", " (xs.map Show.expr)
      | none => ""}" ++
      (is.map fun i => line (n + 1) s!"instance {m} {i.name}").joinDoc
  | .gate _ k st d is | .udpInst _ k st d is =>
    line n s!"{k}{if st.isDefault then "" else " " ++ st.text}" ++
      (d.map fun x => line (n + 1) "delay" ++ expr (n + 2) x).joinDoc ++
      (is.map fun i =>
        line (n + 1) s!"instance{(i.name.map (" " ++ ·)).getD ""}" ++
          (match i.range with
           | some (m, l) => line (n + 2) "range" ++ expr (n + 3) m ++ expr (n + 3) l
           | none => Doc.nil) ++
          (i.terms.map (expr (n + 2))).joinDoc).joinDoc
  | .timeunits _ u pr =>
    line n s!"timeunits{(u.map (" unit " ++ ·)).getD ""}{(pr.map (" precision " ++ ·)).getD ""}"
  | .udp u =>
    line n s!"primitive {u.name} ({String.intercalate ", " u.ports}){if u.sequential then " sequential" else ""}"
  | .dpiExport _ sp cn t nm =>
    line n s!"export \"{sp}\" {if t then "task" else "function"} {nm}{(cn.map (" (C name " ++ · ++ ")")).getD ""}"
  | .modport nm ps is =>
    line n s!"modport {nm} ({String.intercalate ", " (ps.map fun (d, x) => s!"{d.text} {x}")}{if is.isEmpty then "" else ", import " ++ String.intercalate ", " is})"
  | .classDecl c => cls n c
  | .covergroup c => covergroup n c
decreasing_by all_goals sv_decreasing
where
  cls (n : Nat) (c : ClassDecl Ann) : Doc :=
    line n s!"{if c.isVirtual then "virtual " else ""}class {c.name}{(c.base.map (" extends " ++ ·.1)).getD ""}" ++
      (c.params.map (decl (n + 1))).joinDoc ++
      ((sized c.items).map fun
        | ⟨.prop q d, _⟩ =>
          (if q.isStatic then line (n + 1) "static" else Doc.nil) ++
          (if q.isRandc then line (n + 1) "randc" else if q.isRand then line (n + 1) "rand" else Doc.nil) ++
          decl (n + 1) d
        | ⟨.method q f, _⟩ =>
          (if q.isVirtual then line (n + 1) "virtual" else Doc.nil) ++ subroutine (n + 1) f
        | ⟨.proto _ f, _⟩ => line (n + 1) s!"pure virtual {f.name} : {f.ann.self}"
        | ⟨.constraint q nm p b, _⟩ =>
          let what := if q.isPure then "pure constraint" else if p.isSome then "constraint prototype"
            else "constraint"
          line (n + 1) s!"{if q.isStatic then "static " else ""}{what} {nm}" ++
            (b.map (constraint (n + 2))).joinDoc
        | ⟨.cls c', _⟩ => cls (n + 1) c'
        | ⟨.covergroup g, _⟩ => covergroup (n + 1) g).joinDoc
  termination_by sizeOf c
  decreasing_by cases c; simp_all; omega
  constraint (n : Nat) : ConstraintItem Ann → Doc
    | .expr s e none => line n (if s then "soft" else "constraint expression") ++ expr (n + 1) e
    | .expr s e (some ds) =>
      line n s!"{if s then "soft " else ""}dist" ++ expr (n + 1) e ++
        (ds.map fun d =>
          let w := match d.weight with
            | some (true, _) => " :=" | some (false, _) => " :/" | none => ""
          line (n + 1) (if d.range.isNone then "default" ++ w else "item" ++ w) ++
            (d.range.map (expr (n + 2))).getD Doc.nil ++
            ((d.weight.map fun (_, x) => expr (n + 2) x).getD Doc.nil)).joinDoc
    | .unique es => line n "unique" ++ (es.map (expr (n + 1))).joinDoc
    | .implies c b => line n "implication ->" ++ expr (n + 1) c ++ (b.map (constraint (n + 1))).joinDoc
    | .ifElse c t e =>
      line n "if" ++ expr (n + 1) c ++ (t.map (constraint (n + 1))).joinDoc ++
        (match e with
         | some e => line n "else" ++ (e.map (constraint (n + 1))).joinDoc
         | none => Doc.nil)
    | .foreach a vs b =>
      line n s!"foreach [{String.intercalate ", " (vs.map (·.getD ""))}]" ++ expr (n + 1) a ++
        (b.map (constraint (n + 1))).joinDoc
    | .disableSoft e => line n "disable soft" ++ expr (n + 1) e
    | .solve b f =>
      line n "solve" ++ (b.map (expr (n + 1))).joinDoc ++ line n "before" ++ (f.map (expr (n + 1))).joinDoc
  genBlock (n : Nat) : GenBlock Ann → Doc
    | .mk nm is => line n s!"generate block{(nm.map (" " ++ ·)).getD ""}" ++
        (is.map (item (n + 1))).joinDoc

def module (m : Module Ann) : Doc :=
  line 0 s!"{m.kind.name} {m.name}" ++ (m.imports.map (decl 1)).joinDoc ++
    (m.params.map (decl 1)).joinDoc ++
    (m.ports.map fun p =>
      let dir := match p.intf with
        | some (i, mp) => s!"interface {i.getD "*"}{(mp.map ("." ++ ·)).getD ""}"
        | none => (p.dir.map Dir.text).getD (if m.ansi then "(inherited)" else "")
      declarator 1 s!"port {dir}" p.d).joinDoc ++
    (m.items.map (item 1)).joinDoc

/-- The annotated tree, one line per node; a newline if there are no
descriptions. -/
def source (src : SourceText Ann) : Doc :=
  if src.isEmpty then .text "\n" else
  (src.map fun
    | .module m => module m
    | .package p => line 0 s!"package {p.name}" ++ (p.items.map (item 1)).joinDoc
    | .item i => line 0 "compilation unit item" ++ item 1 i).joinDoc

end Print
end SV
