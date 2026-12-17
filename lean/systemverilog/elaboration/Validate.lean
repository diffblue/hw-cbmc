/-
  Translation validation: check the output of the (unverified) type
  checker against the specification.

  For every expression of the annotated tree, `SelfRule` is checked at
  every node by the decision procedure `Expr.decForall`.  Together with
  `propagate_sound` and `no_truncation` (which hold for every output of
  `propagate`), this establishes the Clause 11 rules for the printed tree.
-/
import elaboration.NoTrunc
import elaboration.Items

namespace SV
namespace Validate

def optE : Option (Expr Ann) → List (Expr Ann)
  | some e => [e]
  | none => []

mutual
def dim : Dim Ann → List (Expr Ann)
  | .range m l => [m, l]
  | .size n => [n]
  | .unsized => []
  | .queue b => optE b
  | .assoc k => optE k
  | .assocType t => dataType t
termination_by d => sizeOf d

def dataType : DataType Ann → List (Expr Ann)
  | .vec _ _ ds | .implicit _ ds => (ds.map dim).flatten
  | .named _ _ ps ds => (ps.map paramConn).flatten ++ (ds.map dim).flatten
  | .enum b is ds =>
    (match b with | some y => dataType y | none => []) ++ (is.map fun | .mk _ v => optE v).flatten ++ (ds.map dim).flatten
  | .struct _ _ _ ms ds =>
    ((sized ms).map fun ⟨.mk t _ ud, _⟩ => dataType t ++ ((sized ud).map fun ⟨d, _⟩ => dim d).flatten).flatten ++ (ds.map dim).flatten
  | .typeOf e => [e]
  | _ => []
termination_by d => sizeOf d
decreasing_by all_goals sv_decreasing

def paramConn : ParamConn Ann → List (Expr Ann)
  | .ordered e => [e] | .named _ e => optE e
  | .orderedType t | .namedType _ t => dataType t
termination_by d => sizeOf d
end

def declarator (d : Declarator Ann) : List (Expr Ann) :=
  (d.udims.map dim).flatten ++ optE d.init

def decl : Decl Ann → List (Expr Ann)
  | .var _ _ dt ds | .param _ dt ds => dataType dt ++ (ds.map declarator).flatten
  | .net _ _ dt d ds => dataType dt ++ d ++ (ds.map declarator).flatten
  | .typeParam _ _ dt _ => (match dt with | some y => dataType y | none => [])
  | .typedef dt _ ud _ => dataType dt ++ (ud.map dim).flatten
  | .nettype dt _ _ _ => dataType dt
  | .import .. | .genvar _ | .forwardType .. => []
  | .letDecl _ _ ps _ => ps.flatMap fun p => (p.dt.map dataType).getD []

def timing : Timing Ann → List (Expr Ann)
  | .delay e => [e]
  | .star => []
  | .repeat_ n ev => n :: timing ev
  | .event evs => (evs.map fun ev => ev.e :: optE ev.iff).flatten

def range (r : SRange Ann) : List (Expr Ann) :=
  r.lo :: (match r.hi with | some (some h) => [h] | _ => [])

def sva : Sva Ann → List (Expr Ann)
  | .bool e => [e]
  | .inst _ _ as => (as.map sva).flatten
  | .delay l r s => (match l with | some y => sva y | none => []) ++ range r ++ sva s
  | .rep _ s r => sva s ++ range r
  | .and_ l r | .or_ l r | .intersect l r | .within l r | .throughout l r
  | .implication _ l r | .followedBy _ l r | .implies l r | .iff l r | .until _ _ l r =>
    sva l ++ sva r
  | .firstMatch s | .strong s | .weak s | .not_ s => sva s
  | .clocked t s => timing t ++ sva s
  | .ifElse c t e => c :: sva t ++ (match e with | some y => sva y | none => [])
  | .nexttime _ n p => optE n ++ sva p
  | .always _ r p | .eventually _ r p => (match r with | some y => range y | none => []) ++ sva p
  | .abort _ _ c p => c :: sva p
  | .matchItems s is => sva s ++ is
  | .locals ds s => (ds.map decl).flatten ++ sva s

def stmt : Stmt Ann → List (Expr Ann)
  | .null | .brk | .cont | .disable _ | .waitFork | .disableFork | .ret none => []
  | .blocking l _ c r | .nonblocking l c r => l :: (match c with | some y => timing y | none => []) ++ [r]
  | .expr e _ | .trigger e | .ret (some e) => [e]
  | .ntrigger c e => (match c with | some y => timing y | none => []) ++ [e]
  | .ifStmt _ c t e => c :: stmt t ++ (match e with | some y => stmt y | none => [])
  | .caseStmt _ _ _ e is => e :: ((sized is).map fun ⟨.mk ls b, _⟩ => ls ++ stmt b).flatten
  | .block _ _ ds b => (ds.map decl).flatten ++ (b.map stmt).flatten
  | .forLoop i c s b =>
    (i.map fun | .decl dt d => dataType dt ++ declarator d | .assign l r => [l, r]).flatten ++
      optE c ++ s ++ stmt b
  | .whileLoop c b | .doWhile b c | .repeatLoop c b | .wait c b => c :: stmt b
  | .forever b => stmt b
  | .timed t b => timing t ++ stmt b
  | .assertion _ _ _ c p f => c :: (match p with | some y => stmt y | none => []) ++ (match f with | some y => stmt y | none => [])
  | .concurrent c => conc c
  | .foreach a _ b => a :: stmt b
  | .procAssign _ l r => l :: optE r
  | .randcase is => ((sized is).map fun ⟨.mk ls b, _⟩ => ls ++ stmt b).flatten
  | .randsequence _ ps => (ps.map rsProduction).flatten
decreasing_by all_goals sv_decreasing
where
  rsProduction : RsProduction Ann → List (Expr Ann)
    | .mk _ r _ pts rules =>
      dataType r ++ (pts.map fun p => dataType p.dt ++ declarator p.d).flatten ++
        (rules.map rsRule).flatten
  rsRule : RsRule Ann → List (Expr Ann)
    | .mk ps w c => (ps.map rsProd).flatten ++ optE w ++ (match c with | some y => stmt y | none => [])
    | .randJoin b is => optE b ++ (is.map rsProd).flatten
  rsProd : RsProd Ann → List (Expr Ann)
    | .item _ _ as => as
    | .code s => stmt s
    | .ifElse c t e => c :: rsProd t ++ (match e with | some y => rsProd y | none => [])
    | .rep k p => k :: rsProd p
    | .case e is => e :: ((sized is).map fun ⟨(ls, p), _⟩ => ls ++ rsProd p).flatten
  decreasing_by all_goals sv_decreasing
  conc : ConcAssert Ann → List (Expr Ann)
    | .mk _ _ _ clk dis p pa fa =>
      (match clk with | some y => timing y | none => []) ++ optE dis ++ sva p ++ (match pa with | some y => stmt y | none => []) ++
        (match fa with | some y => stmt y | none => [])

def subroutine (f : Subroutine Ann) : List (Expr Ann) :=
  dataType f.ret ++ (f.ports.map fun p => dataType p.dt ++ declarator p.d).flatten ++
    (f.decls.map decl).flatten ++ (f.body.map stmt).flatten

def item : Item Ann → List (Expr Ann)
  | .decl d => decl d
  | .portDecl _ _ _ dt ds => dataType dt ++ (ds.map declarator).flatten
  | .contAssign _ d as => d ++ (as.map fun a => [a.lhs, a.rhs]).flatten
  | .initial s | .final s | .always _ s => stmt s
  | .subroutine f => subroutine f
  | .inst _ _ ps is =>
    (ps.map fun
      | .ordered e => [e] | .named _ e => optE e
      | .orderedType t | .namedType _ t => dataType t).flatten ++
    (is.map fun i => (i.udims.map dim).flatten ++ (i.conns.map fun
      | .ordered e | .named _ e => optE e
      | _ => []).flatten).flatten
  | .genRegion is => (is.map item).flatten
  | .genFor _ _ i c s b => [i, c, s] ++ genBlock b
  | .genIf c t e => c :: genBlock t ++ (match e with | some y => genBlock y | none => [])
  | .genCase e cs => e :: ((sized cs).map fun ⟨.mk ls b, _⟩ => ls ++ genBlock b).flatten
  | .genBlock b => genBlock b
  | .elabTask _ as => as
  | .assertion _ s => stmt s
  | .concurrent c => stmt.conc c
  | .svaDecl d => optE d.disableIff ++ sva d.body
  | .defaultClocking t => timing t
  | .clocking _ _ _ t sk sigs =>
    timing t ++ sk ++ (sigs.map fun s => optE s.e ++ s.skews).flatten
  | .defaultDisable e => [e]
  | .modport .. | .dpiExport .. | .pkgExport .. | .timeunits .. | .udp _ => []
  | .defparam _ as => as.map (·.2)
  | .gate _ _ _ d is | .udpInst _ _ _ d is =>
    d ++ (is.map fun i => (match i.range with | some (m, l) => [m, l] | none => []) ++ i.terms).flatten
  | .dpiImport _ _ _ _ f => subroutine f
  | .classDecl c => cls c
decreasing_by all_goals sv_decreasing
where
  cls (c : ClassDecl Ann) : List (Expr Ann) :=
    (c.params.map decl).flatten ++ c.baseArgs ++
    ((sized c.items).map fun
      | ⟨.prop _ d, _⟩ => decl d
      | ⟨.method _ f, _⟩ | ⟨.proto _ f, _⟩ => subroutine f
      | ⟨.constraint _ _ _ b, _⟩ => (b.map constraint).flatten
      | ⟨.cls c', _⟩ => cls c').flatten
  termination_by sizeOf c
  decreasing_by cases c; simp_all; omega
  constraint : ConstraintItem Ann → List (Expr Ann)
    | .expr _ e d => e :: ((d.getD []).map fun di => di.range.toList ++ (di.weight.map (·.2)).toList).flatten
    | .unique es => es
    | .implies c b => c :: (b.map constraint).flatten
    | .ifElse c t e => c :: (t.map constraint).flatten ++ (match e with | some l => (l.map constraint).flatten | none => [])
    | .foreach a _ b => a :: (b.map constraint).flatten
    | .disableSoft e => [e]
    | .solve b f => b ++ f
  genBlock : GenBlock Ann → List (Expr Ann)
    | .mk _ is => (is.map item).flatten

def source (src : SourceText Ann) : List (Expr Ann) :=
  (src.map fun
    | .module m =>
      (m.imports.map decl).flatten ++ (m.params.map decl).flatten ++
      (m.ports.map fun p => ((p.dt.map dataType).getD []) ++ declarator p.d).flatten ++
      (m.items.map item).flatten
    | .package p => (p.items.map item).flatten
    | .item i => item i).flatten

/-- Check `SelfRule` at every node of every expression. Returns the
number of expressions checked, or the first violating expression. -/
def check (src : SourceText Ann) : Except (Expr Ann) Nat := do
  let es := source src
  for e in es do
    unless decide ((e.map Ann.self).Forall SelfRule) do throw e
  return es.length

end Validate
end SV
