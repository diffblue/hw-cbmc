/-
Module: Properties of TLA+ parse trees

Predicates on the parse tree (`Syntax/Tree.lean`) used to state what the
parser of `src/tlalang/tla_parser.cpp` guarantees about its result:

* the precedence discipline of `parsert::parse_expr_result` and
  `parsert::parse_prefix` (precedence ranges as in Table 6 of "Specifying
  Systems"; operators with overlapping ranges must be parenthesized, as by
  SANY), and
* the column rule of bulleted `/\` and `\/` lists (`parsert::peek` with the
  `limits` stack): every part of an item lies strictly to the right of the
  bullet.

No implementation here; the theorems are in `Spec/Parser.lean`.
-/
import TlaFrontend.Syntax.Token
import TlaFrontend.Syntax.Tree
import TlaFrontend.Impl.Precedence

namespace TlaFrontend

/-! ## Every node and definition of a tree -/

mutual
/-- `Node.Every p q n`: `p` holds for `n` and every node below it, `q` for
every definition below it (LET definitions and, inside them, their bounds,
bodies and substitutions). -/
def Node.Every (p : Node → Prop) (q : Definition → Prop) : Node → Prop
  | .mk k t ops l c par defs =>
    p (.mk k t ops l c par defs) ∧ Node.EveryList p q ops ∧
      Definition.EveryList p q defs

/-- `Node.Every` for every element of a list. -/
def Node.EveryList (p : Node → Prop) (q : Definition → Prop) :
    List Node → Prop
  | [] => True
  | n :: ns => Node.Every p q n ∧ Node.EveryList p q ns

/-- `Node.Every` for the nodes of a list of WITH substitutions. -/
def Node.EverySubst (p : Node → Prop) (q : Definition → Prop) :
    List (String × Node) → Prop
  | [] => True
  | (_, n) :: rest => Node.Every p q n ∧ Node.EverySubst p q rest

/-- `q` holds for a definition, and `Node.Every p q` for its nodes. -/
def Definition.Every (p : Node → Prop) (q : Definition → Prop) :
    Definition → Prop
  | .mk k name params bounds body isLocal l c m subst =>
    q (.mk k name params bounds body isLocal l c m subst) ∧
      Node.EveryList p q bounds ∧ Node.EveryList p q body ∧
      Node.EverySubst p q subst

/-- `Definition.Every` for every element of a list. -/
def Definition.EveryList (p : Node → Prop) (q : Definition → Prop) :
    List Definition → Prop
  | [] => True
  | d :: ds => Definition.Every p q d ∧ Definition.EveryList p q ds
end

/-- Every node and definition of a module: the definitions, named
instances, assumptions and the substitutions of unnamed instances. -/
def Module.Every (p : Node → Prop) (q : Definition → Prop) (m : Module) :
    Prop :=
  (∀ d ∈ m.definitions, Definition.Every p q d) ∧
  (∀ d ∈ m.namedInstances, Definition.Every p q d) ∧
  (∀ a ∈ m.assumptions, Node.Every p q a.expr) ∧
  (∀ i ∈ m.instances, Node.EverySubst p q i.substitutions)

/-! ## Precedence -/

/-- An operator node written without parentheses. -/
def Node.isBareOp (n : Node) (k : NodeKind) : Prop :=
  n.parenthesized = false ∧ n.kind = k

/-- The left (first) operand `x` of an infix operator `o`: if `x` is itself
an unparenthesized infix or prefix operator application, its precedence range
lies strictly above the range of `o` (it binds tighter, so no parentheses
are needed), except for a left-associated chain of the same associative
operator, which is not flattened. -/
def LeftOK (o : String) (x : Node) : Prop :=
  (x.isBareOp .infix → ∃ po px, infixPrec o = some po ∧
      infixPrec x.text = some px ∧
      (po.high < px.low ∨
        (x.text = o ∧ po.assoc = true ∧ isFlattened o = false))) ∧
  (x.isBareOp .pre → ∃ po pp, infixPrec o = some po ∧
      prefixPrec x.text = some pp ∧ po.high < pp.low)

/-- An operand `y` of an operator whose range ends at `h`, other than the
left operand of an infix operator: if `y` is an unparenthesized infix
operator application, its range lies strictly above `h`.  (An operand that
is a prefix operator application is unconstrained, as in `a ^ -b`.) -/
def AboveOK (h : Nat) (y : Node) : Prop :=
  y.isBareOp .infix → ∃ py, infixPrec y.text = some py ∧ h < py.low

/-- The precedence property of the left operand of an infix node: the node
is a known infix operator with at least two operands, the first satisfies
`LeftOK`. -/
def LeftLocal (n : Node) : Prop :=
  n.kind = .infix → ∃ po x xs, infixPrec n.text = some po ∧
    n.operands = x :: xs ∧ xs ≠ [] ∧ LeftOK n.text x

/-- The precedence property of the other operands: of infix nodes (all but
the first operand) and of prefix nodes (the only operand). -/
def AboveLocal (n : Node) : Prop :=
  (n.kind = .infix → ∃ po, infixPrec n.text = some po ∧
      ∀ y ∈ n.operands.tail, AboveOK po.high y) ∧
  (n.kind = .pre → ∃ pp, prefixPrec n.text = some pp ∧
      ∀ y ∈ n.operands, AboveOK pp.high y)

/-! ## Bulleted lists -/

/-- A column lies strictly right of the limit, if there is one. -/
def ColAbove (lim : Option Nat) (col : Nat) : Prop :=
  match lim with
  | none => True
  | some l => l < col

/-- Every node and definition of `x` starts strictly right of column `b`. -/
def RightOf (b : Nat) (x : Node) : Prop :=
  Node.Every (fun y => b < y.column) (fun d => b < d.column) x

/-- The column rule of a bulleted list: every node (and LET definition) in
an item of a `bullets` node starts strictly to the right of the column of
the (first) bullet, which is the column of the `bullets` node. -/
def BulletLocal (n : Node) : Prop :=
  n.kind = .bullets → n.operands ≠ [] ∧ ∀ x ∈ n.operands, RightOf n.column x

/-! ## Basic lemmas -/

mutual
/-- `Node.Every` is monotone in its predicates. -/
theorem Node.Every.mono {p p' : Node → Prop} {q q' : Definition → Prop}
    (hp : ∀ n, p n → p' n) (hq : ∀ d, q d → q' d) :
    (n : Node) → Node.Every p q n → Node.Every p' q' n
  | .mk _ _ ops _ _ _ defs, h =>
    ⟨hp _ h.1, Node.EveryList.mono hp hq ops h.2.1,
      Definition.EveryList.mono hp hq defs h.2.2⟩

/-- `Node.EveryList` is monotone in its predicates. -/
theorem Node.EveryList.mono {p p' : Node → Prop} {q q' : Definition → Prop}
    (hp : ∀ n, p n → p' n) (hq : ∀ d, q d → q' d) :
    (ns : List Node) → Node.EveryList p q ns → Node.EveryList p' q' ns
  | [], _ => trivial
  | n :: ns, h => ⟨Node.Every.mono hp hq n h.1, Node.EveryList.mono hp hq ns h.2⟩

/-- `Node.EverySubst` is monotone in its predicates. -/
theorem Node.EverySubst.mono {p p' : Node → Prop} {q q' : Definition → Prop}
    (hp : ∀ n, p n → p' n) (hq : ∀ d, q d → q' d) :
    (s : List (String × Node)) → Node.EverySubst p q s →
      Node.EverySubst p' q' s
  | [], _ => trivial
  | (_, n) :: rest, h =>
    ⟨Node.Every.mono hp hq n h.1, Node.EverySubst.mono hp hq rest h.2⟩

/-- `Definition.Every` is monotone in its predicates. -/
theorem Definition.Every.mono {p p' : Node → Prop} {q q' : Definition → Prop}
    (hp : ∀ n, p n → p' n) (hq : ∀ d, q d → q' d) :
    (d : Definition) → Definition.Every p q d → Definition.Every p' q' d
  | .mk _ _ _ bounds body _ _ _ _ subst, h =>
    ⟨hq _ h.1, Node.EveryList.mono hp hq bounds h.2.1,
      Node.EveryList.mono hp hq body h.2.2.1,
      Node.EverySubst.mono hp hq subst h.2.2.2⟩

/-- `Definition.EveryList` is monotone in its predicates. -/
theorem Definition.EveryList.mono {p p' : Node → Prop}
    {q q' : Definition → Prop}
    (hp : ∀ n, p n → p' n) (hq : ∀ d, q d → q' d) :
    (ds : List Definition) → Definition.EveryList p q ds →
      Definition.EveryList p' q' ds
  | [], _ => trivial
  | d :: ds, h =>
    ⟨Definition.Every.mono hp hq d h.1, Definition.EveryList.mono hp hq ds h.2⟩
end

/-- `Module.Every` is monotone in its predicates. -/
theorem Module.Every.mono {p p' : Node → Prop} {q q' : Definition → Prop}
    (hp : ∀ n, p n → p' n) (hq : ∀ d, q d → q' d) {m : Module}
    (h : Module.Every p q m) : Module.Every p' q' m :=
  ⟨fun d hd => Definition.Every.mono hp hq d (h.1 d hd),
   fun d hd => Definition.Every.mono hp hq d (h.2.1 d hd),
   fun a ha => Node.Every.mono hp hq a.expr (h.2.2.1 a ha),
   fun i hi => Node.EverySubst.mono hp hq i.substitutions (h.2.2.2 i hi)⟩

end TlaFrontend
