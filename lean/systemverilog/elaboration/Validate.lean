/-
  Translation validation: check the output of the (unverified) type
  checker against the specification.

  Every expression of the annotated tree is checked by `exprCheck`
  (`Check.lean`): `SelfRule`, `DeclRule`, `PropRule` and `NT` at every
  node.  The expression and the labels of a case statement (and of a
  generate `case` and a `case` production of a `randsequence`) are
  checked together, as the operands of an `inside` (12.5: they are
  compared at their common type), so that their annotations, which are
  built outside `propagate`, follow `PropRule` too.

  The walk also collects the declarations of the design (`DeclTable`):
  the declared type of each declarator, typedef, type parameter, enum
  name and genvar, and the return types of the subroutines, recorded as
  `Mark`s next to the expressions (`Acc`).  The walk and the check are
  linear in the size of the design (apart from comparisons of types that
  are equal but not shared).
-/
import elaboration.Check
import elaboration.Items

namespace SV
namespace Validate

/-- A declaration in the walk: a name with its type, an enum type (whose
names it declares), a function with its return type, a name whose type
is not recorded (loop variables of `foreach`). -/
inductive Mark where
  | decl (n : String) (t : Ty)
  | enum (t : Ty)
  | ret (n : String) (t : Ty)
  | wild (n : String)

/-- The expressions of the walk, in order, and its declarations. -/
structure Acc where
  es : Array (Expr Ann) := #[]
  ms : Array Mark := #[]
  /-- the type of the last declaration, whose enum types are recorded -/
  last : Option Ty := none

@[inline] def Acc.push (acc : Acc) (e : Expr Ann) : Acc := { acc with es := acc.es.push e }
@[inline] def Acc.mark (acc : Acc) (m : Mark) : Acc := { acc with ms := acc.ms.push m }

def optE (acc : Acc) : Option (Expr Ann) → Acc
  | some e => acc.push e
  | none => acc

mutual
/-- The enum types within a type (also in structure members and array
elements), whose names are declared by the type (6.19). -/
def tyEnums : Ty → List Ty
  | t@(.enum _ _ _) => [t]
  | .struct _ _ _ _ ms => membersEnums ms
  | .packedArr e _ => tyEnums e
  | .unpacked e _ => tyEnums e
  | _ => []
def membersEnums : Members → List Ty
  | .nil => []
  | .cons _ t ms => tyEnums t ++ membersEnums ms
end

/-- The markers of a name declared with the type `t`, and of the enum
types in `t` (`$enum`, whose names `declTable` declares once per enum
type, not once per declarator of the type). -/
def declMarks (acc : Acc) (n : String) (t : Ty) : Acc :=
  let acc := acc.mark (.decl n t)
  -- the declarators of a list usually share their type object (then the
  -- comparison is by pointer): its enum types are recorded once
  if acc.last.any fun u => @decide (u = t) (tyDecEqFast u t) then acc
  else { (tyEnums t).foldl (fun acc e => acc.mark (.enum e)) acc with last := some t }

mutual
def dim (acc : Acc) : Dim Ann → Acc
  | .range m l => (acc.push m).push l
  | .size n => acc.push n
  | .unsized => acc
  | .queue b => optE acc b
  | .assoc k => optE acc k
  | .assocType t => dataType acc t
termination_by d => sizeOf d

def dataType (acc : Acc) : DataType Ann → Acc
  | .vec _ _ ds | .implicit _ ds => (sized ds).foldl (fun acc x => dim acc x.1) acc
  | .named _ _ ps ds =>
    (sized ds).foldl (fun acc x => dim acc x.1) ((sized ps).foldl (fun acc x => paramConn acc x.1) acc)
  | .enum b is ds =>
    let acc := match b with | some y => dataType acc y | none => acc
    let acc := is.foldl (fun acc x => match x with | .mk _ v => optE acc v) acc
    (sized ds).foldl (fun acc x => dim acc x.1) acc
  | .struct _ _ _ ms ds =>
    let acc := (sized ms).foldl (fun acc ⟨.mk t _ ud, _⟩ =>
      (sized ud).foldl (fun acc x => dim acc x.1) (dataType acc t)) acc
    (sized ds).foldl (fun acc x => dim acc x.1) acc
  | .typeOf e => acc.push e
  | _ => acc
termination_by d => sizeOf d
decreasing_by all_goals sv_decreasing

def paramConn (acc : Acc) : ParamConn Ann → Acc
  | .ordered e => acc.push e | .named _ e => optE acc e
  | .orderedType t | .namedType _ t => dataType acc t
termination_by d => sizeOf d
end

def dims (acc : Acc) (ds : List (Dim Ann)) : Acc := ds.foldl dim acc

def pushAll (acc : Acc) (es : List (Expr Ann)) : Acc := es.foldl (·.push ·) acc

def declarator (acc : Acc) (d : Declarator Ann) : Acc :=
  optE (dims (declMarks acc d.name d.ann.self) d.udims) d.init

def declarators (acc : Acc) (ds : List (Declarator Ann)) : Acc := ds.foldl declarator acc

def decl (acc : Acc) : Decl Ann → Acc
  | .var _ _ dt ds | .param _ dt ds => declarators (dataType acc dt) ds
  | .net _ _ dt d ds => declarators (pushAll (dataType acc dt) d) ds
  | .typeParam _ n dt a =>
    let acc := declMarks acc n a.self
    match dt with | some y => dataType acc y | none => acc
  | .typedef dt n ud a => dims (dataType (declMarks acc n a.self) dt) ud
  | .nettype dt _ _ _ => dataType acc dt
  | .genvar ns => ns.foldl (fun acc n => acc.mark (.decl n Ty.int)) acc
  | .import .. | .forwardType .. => acc
  | .letDecl _ _ ps _ => ps.foldl (fun acc p => match p.dt with | some y => dataType acc y | none => acc) acc

def decls (acc : Acc) (ds : List (Decl Ann)) : Acc := ds.foldl decl acc

def timing (acc : Acc) : Timing Ann → Acc
  | .delay e => acc.push e
  | .star => acc
  | .repeat_ n ev => timing (acc.push n) ev
  | .event evs => evs.foldl (fun acc ev => optE (acc.push ev.e) ev.iff) acc

def optTiming (acc : Acc) : Option (Timing Ann) → Acc
  | some t => timing acc t
  | none => acc

def range (acc : Acc) (r : SRange Ann) : Acc :=
  let acc := acc.push r.lo
  match r.hi with | some (some h) => acc.push h | _ => acc

def sva (acc : Acc) : Sva Ann → Acc
  | .bool e => acc.push e
  | .inst _ _ as => (sized as).foldl (fun acc x => sva acc x.1) acc
  | .delay l r s =>
    let acc := match l with | some y => sva acc y | none => acc
    sva (range acc r) s
  | .rep _ s r => range (sva acc s) r
  | .and_ l r | .or_ l r | .intersect l r | .within l r | .throughout l r
  | .implication _ l r | .followedBy _ l r | .implies l r | .iff l r | .until _ _ l r =>
    sva (sva acc l) r
  | .firstMatch s | .strong s | .weak s | .not_ s => sva acc s
  | .clocked t s => sva (timing acc t) s
  | .ifElse c t e =>
    let acc := sva (acc.push c) t
    match e with | some y => sva acc y | none => acc
  | .nexttime _ n p => sva (optE acc n) p
  | .always _ r p | .eventually _ r p =>
    sva (match r with | some y => range acc y | none => acc) p
  | .abort _ _ c p => sva (acc.push c) p
  | .matchItems s is => pushAll (sva acc s) is
  | .locals ds s => sva (decls acc ds) s
termination_by s => sizeOf s
decreasing_by all_goals sv_decreasing

/-- The ports of a subroutine or production. -/
def tfPorts (acc : Acc) (ps : List (TfPort Ann)) : Acc :=
  ps.foldl (fun acc p => declarator (dataType acc p.dt) p.d) acc

/-- The formals of a sequence or property declaration. -/
def svaPorts (acc : Acc) (ps : List (SvaPort Ann)) : Acc :=
  ps.foldl (fun acc p =>
    let acc := match p.kind with | .data dt => dataType acc dt | _ => acc
    match p.ann with | some a => declMarks acc p.name a.self | none => acc) acc

/-- The initializations of a `for` loop. -/
def forInits (acc : Acc) (is : List (ForInit Ann)) : Acc :=
  is.foldl (fun acc x => match x with
    | .decl dt d => declarator (dataType acc dt) d | .assign l r => (acc.push l).push r) acc

/-- The loop variables of a `foreach`. -/
def wilds (acc : Acc) (vs : List (Option String)) : Acc :=
  vs.foldl (fun acc v => match v with | some n => acc.mark (.wild n) | none => acc) acc

def caseLabels (is : List (CaseItem Ann)) : List (Expr Ann) := is.flatMap fun | .mk ls _ => ls

def rsLabels (is : List (List (Expr Ann) × RsProd Ann)) : List (Expr Ann) := is.flatMap (·.1)

/-- The case expression and labels (`caseRoot`). -/
def caseAcc (acc : Acc) (e : Expr Ann) (labels : List (Expr Ann)) : Acc :=
  pushAll acc (caseRoot e labels)

def stmt (acc : Acc) : Stmt Ann → Acc
  | .null | .brk | .cont | .disable _ | .waitFork | .disableFork | .ret _ none => acc
  | .blocking l _ c r | .nonblocking l c r => (optTiming (acc.push l) c).push r
  | .expr e _ | .trigger e | .ret _ (some e) => acc.push e
  | .ntrigger c e => (optTiming acc c).push e
  | .ifStmt _ c t (some y) => stmt (stmt (acc.push c) t) y
  | .ifStmt _ c t none => stmt (acc.push c) t
  | .caseStmt _ _ _ e is =>
    (sized is).foldl (fun acc ⟨.mk _ b, _⟩ => stmt acc b)
      (caseAcc acc e (caseLabels is))
  | .block _ _ ds b => (sized b).foldl (fun acc x => stmt acc x.1) (decls acc ds)
  | .forLoop i c s b =>
    let acc := forInits acc i
    stmt (pushAll (optE acc c) s) b
  | .whileLoop c b | .doWhile b c | .repeatLoop c b | .wait c b => stmt (acc.push c) b
  | .forever b => stmt acc b
  | .timed t b => stmt (timing acc t) b
  | .assertion _ _ _ c (some p) (some f) => stmt (stmt (acc.push c) p) f
  | .assertion _ _ _ c (some p) none => stmt (acc.push c) p
  | .assertion _ _ _ c none (some f) => stmt (acc.push c) f
  | .assertion _ _ _ c none none => acc.push c
  | .concurrent c => conc acc c
  | .foreach a vs b =>
    stmt (wilds (acc.push a) vs) b
  | .procAssign _ l r => optE (acc.push l) r
  | .randcase is => (sized is).foldl (fun acc ⟨.mk ls b, _⟩ => stmt (pushAll acc ls) b) acc
  | .randsequence _ ps => (sized ps).foldl (fun acc x => rsProduction acc x.1) acc
termination_by s => sizeOf s
decreasing_by all_goals sv_decreasing
where
  rsProduction (acc : Acc) : RsProduction Ann → Acc
    | .mk _ r _ pts rules =>
      let acc := tfPorts (dataType acc r) pts
      (sized rules).foldl (fun acc x => rsRule acc x.1) acc
  termination_by x => sizeOf x
  rsRule (acc : Acc) : RsRule Ann → Acc
    | .mk ps w (some y) => stmt (optE ((sized ps).foldl (fun acc x => rsProd acc x.1) acc) w) y
    | .mk ps w none => optE ((sized ps).foldl (fun acc x => rsProd acc x.1) acc) w
    | .randJoin b is => (sized is).foldl (fun acc x => rsProd acc x.1) (optE acc b)
  termination_by x => sizeOf x
  rsProd (acc : Acc) : RsProd Ann → Acc
    | .item _ _ as => pushAll acc as
    | .code s => stmt acc s
    | .ifElse c t (some y) => rsProd (rsProd (acc.push c) t) y
    | .ifElse c t none => rsProd (acc.push c) t
    | .rep k p => rsProd (acc.push k) p
    | .case e is =>
      (sized is).foldl (fun acc ⟨(_, p), _⟩ => rsProd acc p) (caseAcc acc e (rsLabels is))
  termination_by x => sizeOf x
  decreasing_by all_goals sv_decreasing
  conc (acc : Acc) : ConcAssert Ann → Acc
    | .mk _ _ _ clk dis p (some pa) (some fa) => stmt (stmt (sva (optE (optTiming acc clk) dis) p) pa) fa
    | .mk _ _ _ clk dis p (some pa) none => stmt (sva (optE (optTiming acc clk) dis) p) pa
    | .mk _ _ _ clk dis p none (some fa) => stmt (sva (optE (optTiming acc clk) dis) p) fa
    | .mk _ _ _ clk dis p none none => sva (optE (optTiming acc clk) dis) p
  termination_by x => sizeOf x

def subroutine (acc : Acc) (f : Subroutine Ann) : Acc :=
  let acc := (acc.mark (.ret f.name f.ann.self)).mark (.decl f.name f.ann.self)
  let acc := tfPorts (dataType acc f.ret) f.ports
  f.body.foldl stmt (decls acc f.decls)

/-- The values and ranges of bins (`covergroup_range_list`): a range is
its two bounds, each self-determined (`$` is not an expression). -/
def covRanges (acc : Acc) (items : List (Expr Ann)) : Acc :=
  items.foldl (fun acc x => match x with
    | .rangeItem _ lo hi =>
      let bound (acc : Acc) (b : Expr Ann) : Acc := match b with
        | .dollar _ => acc
        | b => acc.push b
      bound (bound acc lo) hi
    | x => acc.push x) acc

def covOptions (acc : Acc) (o : CovOption Ann) : Acc := acc.push o.value

def covSelect (acc : Acc) : SelectExpr Ann → Acc
  | .binsof _ _ _ isect => match isect with | some rs => covRanges acc rs | none => acc
  | .not s => covSelect acc s
  | .and l r | .or l r => covSelect (covSelect acc l) r
  | .withE _ s e m =>
    -- `matches $` is not an expression
    match m with
    | some (.dollar _) => (covSelect acc s).push e
    | m => optE ((covSelect acc s).push e) m
  | .name .. => acc
  | .setExpr _ e m =>
    match m with
    | some (.dollar _) => acc.push e
    | m => optE (acc.push e) m

/-- Does a bins selection have a `with` expression? -/
def covSelectWith : SelectExpr Ann → Bool
  | .withE .. => true
  | .not s => covSelectWith s
  | .and l r | .or l r => covSelectWith l || covSelectWith r
  | _ => false

/-- A covergroup declaration (Clause 19): its formal arguments are
declarations; the iterator `item` of the `with` filters of bins, and the
items of a cross in the `with` expressions of its bins selections, are
names whose types are not recorded. -/
def covergroup (acc : Acc) (c : Covergroup Ann) : Acc :=
  let acc := tfPorts acc (c.ports.getD [])
  let acc := match c.event with
    | .clocking t => timing acc t
    | .sample ps => tfPorts acc ps
    | .block evs =>
      -- the handles of methods, and the indices of the names (19.3)
      let rec idx : Nat → Expr Ann → Acc → Acc
        | 0, _, acc => acc
        | k + 1, .member _ b _, acc => idx k b acc
        | k + 1, .select _ b i, acc => idx k b (acc.push i)
        | _, _, acc => acc
      evs.foldl (fun acc ev => match ev.target with
        | .method _ _ (some o) => acc.push o
        | .block e | .subr _ e => idx 64 e acc
        | _ => acc) acc
    | _ => acc
  c.items.foldl (fun acc it => match it with
    | .option o => covOptions acc o
    | .point cp =>
      let acc := optE (acc.push cp.e) cp.iff
      let acc := match cp.dt with | some t => dataType acc t | none => acc
      cp.items.foldl (fun acc x => match x with
        | .option o => covOptions acc o
        | .bins b =>
          let acc := match b.array with | some (some n) => acc.push n | _ => acc
          let acc := match b.rhs with
            | .ranges items w =>
              let acc := covRanges acc items
              (match w with | some x => (acc.mark (.wild "item")).push x | none => acc)
            | .cpWith _ w => (acc.mark (.wild "item")).push w
            | .setExpr e => acc.push e
            | .trans sets =>
              sets.foldl (fun acc s => s.foldl (fun acc t =>
                let acc := covRanges acc t.items
                match t.rep with
                | some (_, lo, hi) => optE (acc.push lo) hi
                | none => acc) acc) acc
            | .default | .defaultSeq => acc
          optE acc b.iff) acc
    | .cross x =>
      let acc := optE acc x.iff
      x.body.foldl (fun acc y => match y with
        | .option o => covOptions acc o
        | .bins b =>
          let acc := if covSelectWith b.sel then
              x.items.foldl (fun acc (_, n) => acc.mark (.wild n)) acc
            else acc
          optE (covSelect acc b.sel) b.iff
        | .func _ => acc) acc) acc

def item (acc : Acc) : Item Ann → Acc
  | .decl d => decl acc d
  | .portDecl _ _ _ dt ds => declarators (dataType acc dt) ds
  | .intfPortDecl _ _ _ ds => declarators acc ds
  | .contAssign _ d as => as.foldl (fun acc a => (acc.push a.lhs).push a.rhs) (pushAll acc d)
  | .initial s | .final s | .always _ s => stmt acc s
  | .subroutine f => subroutine acc f
  | .inst _ _ ps is =>
    let acc := (sized ps).foldl (fun acc ⟨x, _⟩ => match x with
      | .ordered e => acc.push e | .named _ e => optE acc e
      | .orderedType t | .namedType _ t => dataType acc t) acc
    is.foldl (fun acc i => i.conns.foldl (fun acc x => match x with
      | .ordered e | .named _ e => optE acc e
      | _ => acc) (dims acc i.udims)) acc
  | .genRegion is => (sized is).foldl (fun acc x => item acc x.1) acc
  | .genFor declGv v i c s b =>
    -- a genvar that is declared in the loop (27.4)
    let acc := if declGv then acc.mark (.decl v Ty.int) else acc
    genBlock (((acc.push i).push c).push s) b
  | .genIf c t e =>
    let acc := genBlock (acc.push c) t
    match e with | some y => genBlock acc y | none => acc
  | .genCase e cs =>
    (sized cs).foldl (fun acc ⟨.mk _ b, _⟩ => genBlock acc b)
      (caseAcc acc e (cs.flatMap fun | .mk ls _ => ls))
  | .genBlock b => genBlock acc b
  | .elabTask _ as => pushAll acc as
  | .assertion _ s => stmt acc s
  | .concurrent c => stmt.conc acc c
  | .svaDecl d => sva (optE (svaPorts acc d.ports) d.disableIff) d.body
  | .defaultClocking t => timing acc t
  | .clocking _ _ _ t sk sigs =>
    sigs.foldl (fun acc s => pushAll (optE acc s.e) s.skews) (pushAll (timing acc t) sk)
  | .defaultDisable e => acc.push e
  | .modport .. | .dpiExport .. | .pkgExport .. | .timeunits .. | .udp _ | .bind .. => acc
  | .defparam _ as => as.foldl (fun acc a => acc.push a.2) acc
  | .gate _ _ _ d is | .udpInst _ _ _ d is =>
    is.foldl (fun acc i =>
      pushAll (match i.range with | some (m, l) => (acc.push m).push l | none => acc) i.terms) (pushAll acc d)
  | .dpiImport _ _ _ _ f => subroutine acc f
  | .classDecl c => cls acc c
  | .covergroup c => covergroup acc c
decreasing_by all_goals sv_decreasing
where
  cls (acc : Acc) (c : ClassDecl Ann) : Acc :=
    (sized c.items).foldl (fun acc x => match x with
      | ⟨.prop _ d, _⟩ => decl acc d
      | ⟨.method _ f, _⟩ | ⟨.proto _ f, _⟩ => subroutine acc f
      | ⟨.constraint _ _ _ b, _⟩ => (sized b).foldl (fun acc x => constraint acc x.1) acc
      | ⟨.cls c', _⟩ => cls acc c'
      | ⟨.covergroup g, _⟩ => covergroup acc g) (pushAll (decls acc c.params) c.baseArgs)
  termination_by sizeOf c
  decreasing_by all_goals (cases c; simp_all; omega)
  constraint (acc : Acc) : ConstraintItem Ann → Acc
    | .expr _ e d =>
      (d.getD []).foldl (fun acc di =>
        let acc := match di.range with | some r => acc.push r | none => acc
        match di.weight with | some w => acc.push w.2 | none => acc) (acc.push e)
    | .unique es => pushAll acc es
    | .implies c b => (sized b).foldl (fun acc x => constraint acc x.1) (acc.push c)
    | .ifElse c t e =>
      let acc := (sized t).foldl (fun acc x => constraint acc x.1) (acc.push c)
      match e with | some l => (sized l).foldl (fun acc x => constraint acc x.1) acc | none => acc
    | .foreach a vs b =>
      (sized b).foldl (fun acc x => constraint acc x.1)
        (wilds (acc.push a) vs)
    | .disableSoft e => acc.push e
    | .solve b f => pushAll (pushAll acc b) f
  genBlock (acc : Acc) : GenBlock Ann → Acc
    | .mk _ is => (sized is).foldl (fun acc x => item acc x.1) acc

/-- The expressions of a description. -/
def description (d : Description Ann) : Acc :=
  match d with
  | .module m =>
    let acc := decls (decls {} m.imports) m.params
    let acc := m.ports.foldl (fun acc p =>
      declarator (match p.dt with | some y => dataType acc y | none => acc) p.d) acc
    m.items.foldl item acc
  | .package p => p.items.foldl item {}
  | .item i => item {} i

/-- Names bound within an expression: iterators of `with` clauses
(7.12) and pattern identifiers (12.6). -/
def boundNames (acc : Std.HashSet String) (e : Expr Ann) : Std.HashSet String :=
  let acc := match e with
    -- the names of an inline constraint are looked up in the class first (18.7)
    | .withCall _ _ _ "{}" w => w.idents.foldl (fun acc (_, _, n) => acc.insert n) acc
    | .withCall _ _ _ i _ => (acc.insert i).insert (i ++ ".index")
    | .patVar _ n => acc.insert n
    | _ => acc
  e.children.attach.foldl (fun acc ⟨c, _⟩ => boundNames acc c) acc
termination_by sizeOf e
decreasing_by exact Expr.sizeOf_lt_of_mem_children ‹_›

/-- A cheap key of an enum type, for finding equal enum types. -/
def enumKey : Ty → Option String × Nat × String
  | .enum n _ is => (n, is.length, (is.head?.map (·.1)).getD "")
  | _ => (none, 0, "")

/-- `t` is one of `ts` (compared first by pointer). -/
def memTy (t : Ty) (ts : List Ty) : Bool := ts.any fun u => @decide (u = t) (tyDecEqFast u t)

/-- The declarations of a description (or of the design): the declared
types of names (with the enum names: the enum type and, within the
declaration, as the value of a name may use the earlier names, its base
type, 6.19), the return types of functions, the names whose types are
not recorded, and the enum types of the description by `enumKey`. -/
structure Decls where
  ds : Std.HashMap String (List Ty) := {}
  rs : Std.HashMap String (List Ty) := {}
  ws : Std.HashSet String := {}
  enums : Std.HashMap (Option String × Nat × String) (List Ty) := {}
  /-- the last enum type entered -/
  lastEnum : Option Ty := none

/-- Add a type to the types of a name, unless it is there. -/
def insertTy (t : Ty) (o : Option (List Ty)) : Option (List Ty) :=
  let ts := o.getD []
  some (if memTy t ts then ts else t :: ts)

/-- Enter a declaration.  An enum type equal to an earlier one (found by
`enumKey`, compared first by pointer) adds nothing: the cost does not grow
with the number of declarators of the type times the number of its
names. -/
def Decls.add (d : Decls) : Mark → Decls
  | .decl n t => { d with ds := d.ds.alter n (insertTy t) }
  | .ret n t => { d with rs := d.rs.alter n (insertTy t) }
  | .wild n => { d with ws := d.ws.insert n }
  | .enum t =>
    let k := enumKey t
    let b := d.enums.getD k []
    if d.lastEnum.any (fun u => @decide (u = t) (tyDecEqFast u t)) then d
    else if memTy t b then { d with lastEnum := some t }
    else
      let ds := match t with
        | .enum _ base is => is.foldl (fun m (x, _) => m.alter x fun o => some (t :: base :: o.getD [])) d.ds
        | _ => d.ds
      { d with ds, enums := d.enums.insert k (t :: b), lastEnum := some t }

/-- The declarations of the walk of a description (without the names
bound within its expressions, see `bound`). -/
def collect (acc : Acc) : Decls := acc.ms.foldl Decls.add {}

/-- The names bound within the expressions (iterators of `with` clauses,
pattern identifiers), which are not checked. -/
def bound (d : Decls) (acc : Acc) : Decls := { d with ws := acc.es.foldl boundNames d.ws }

/-- The declarations of two parts of the design.  The types of a name in
different descriptions are not compared (the specializations of a module
have equal types at different addresses, whose comparison costs their
size). -/
def Decls.merge (g l : Decls) : Decls :=
  let app (m : Std.HashMap String (List Ty)) (n : String) (ts : List Ty) :=
    m.alter n fun o => some (match o with | some us => ts ++ us | none => ts)
  { ds := l.ds.fold app g.ds
    rs := l.rs.fold app g.rs
    ws := l.ws.fold (·.insert ·) g.ws }

/-- `t` is the type of a declaration of `n` in `m`, or `n` has no
declaration. -/
def declaredIn (m : Std.HashMap String (List Ty)) (n : String) (t : Ty) : Bool :=
  match m.get? n with
  | some ts => memTy t ts
  | none => true

/-- The table of the declarations `G` of the design, for the expressions
of a description with the declarations `L`.  The declarations of the
description are tried first: its names have the type objects of its
declarations (each specialization of a module elaborates its types anew),
which are then found by pointer, not by a structural comparison (of all
the names of an enum type, for example).  The declarations of the design
are needed only for the other names (of packages, for example); they are
computed on first use. -/
def table (G : Thunk Decls) (L : Decls) : DeclTable where
  ident n t := localIn L.ds n t || (G.get.ws.contains n || declaredIn G.get.ds n t)
  ret n t := localIn L.rs n t || declaredIn G.get.rs n t
where
  localIn (m : Std.HashMap String (List Ty)) (n : String) (t : Ty) : Bool :=
    match m.get? n with
    | some ts => memTy t ts
    | none => false

/-- The declarations of the walk. -/
def declTable (acc : Acc) : DeclTable := let d := collect acc; table (Thunk.pure (bound d acc)) d

/-- A smallest subexpression of `e` that violates the check, for the
error message. -/
def culprit (D : DeclTable) (e : Expr Ann) : Expr Ann :=
  match e.children.attach.find? (fun ⟨c, _⟩ => (exprCheck D c).isSome) with
  | some ⟨c, _⟩ => culprit D c
  | none => e
termination_by sizeOf e
decreasing_by exact Expr.sizeOf_lt_of_mem_children ‹_›

/-- The declarations of the members of an elaborated class
specialization (8.25): the specializations are not part of the annotated
tree, but the methods of a class use the members of its base class with
the types of the specialization that it extends (`pool` of
`uvm_pool #(string, T)`). -/
def classDecls (d : Decls) (c : ClassInfo) : Decls :=
  c.members.foldl (init := d) fun d n s => match s with
    | .var t _ | .constVar t | .param t _ | .typedef t => d.add (.decl n t)
    | .enumConst t _ => d.add (.enum t)
    | .subr _ r _ _ _ => (d.add (.ret n r)).add (.decl n r)
    | _ => d

/-- Check every annotated expression of the source (`exprCheck`), with
the elaborated class specializations `classes`.  Returns the number of
expressions checked, or the rule that fails with the violating
expression and its smallest violating subexpression. -/
def check (src : SourceText Ann) (classes : Std.HashMap String ClassInfo := {}) :
    Except (String × Expr Ann × Expr Ann) Nat := do
  let parts := src.map fun d => let acc := description d; (acc, collect acc)
  let G : Thunk Decls := Thunk.mk fun _ =>
    let g := parts.foldl (fun (g : Decls) (acc, l) => bound (g.merge l) acc) {}
    classes.fold (fun g _ c => classDecls g c) g
  let mut n := 0
  for (acc, l) in parts do
    let D := table G l
    for e in acc.es do
      n := n + 1
      if let some r := exprCheck D e then throw (r, e, culprit D e)
  return n

end Validate
end SV
