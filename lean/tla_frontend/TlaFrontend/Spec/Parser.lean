/-
Module: Specification of the TLA+ parser

What the parser of `src/tlalang/tla_parser.cpp` (`tla_parse` on the tokens
of `tla_scan`, here `TlaFrontend.parseTokens`) guarantees.  The predicates
on parse trees are in `Spec/ParserProps.lean`; the proofs in
`Proof/Parser.lean`.

1. Totality.  The parser terminates on every token array and either
   returns a module or fails with a syntax error (exit code 1) or an
   unsupported construct (exit code 2); there is no third outcome such as
   running out of fuel.  The Lean parser has no fuel: it is defined by
   well-founded recursion on (remaining depth budget, function rank,
   remaining tokens), so its termination is checked by Lean.  The C++
   depth limit (`max_depth = 400`, "expression nested too deeply") is the
   depth budget; every recursion that does not pass a depth guard
   consumes a token.

2. Precedence.  In every successful parse, every unparenthesized operator
   operand binds tighter than its operator: its precedence range lies
   strictly above the operator's range (Table 6 of "Specifying Systems").
   For the left operand of an infix operator this holds except for a
   left-associated chain of one associative operator that is not flattened
   (`a + b + c`); a left operand that is a prefix operator application also
   lies above (`-a + b`).  For the other operands (right operands of infix
   operators, operands of prefix operators) it holds as well; a prefix
   operator application as right operand is unconstrained (`a ^ -b`).  This
   is the tree-level form of the SANY rule that the C++ implements by its
   conflict check: operators with overlapping ranges must be parenthesized.
   It holds for inputs with labels, too: the parse tree has no node for a
   label `l :: e`, and the C++ rejects a label whose removal would change
   the parse (`a = l :: b = c`, as by SANY), so the labelled expression
   lies above the operator before it.  Where SANY does not check this (the
   outermost operator of `e` is `\X`, or `e` is itself labelled), `e` is
   marked parenthesized.

3. Bulleted lists.  In every successful parse, every node (and every LET
   definition) inside an item of a bulleted `/\` or `\/` list starts
   strictly right of the column of the bullet: the column rule ends an item
   at the first token at or left of the bullet column.
-/
import TlaFrontend.Impl.ParserModule

namespace TlaFrontend

/-- (1) The parser is total, and fails only with exit code 1 or 2. -/
def ParserTotal : Prop :=
  ∀ (toks : Array Token) (file : String),
    (∃ m, parseTokens toks file = .ok m) ∨
    (∃ e, parseTokens toks file = .error e ∧
      (e.exitCode = 1 ∨ e.exitCode = 2))

/-- (2a) The left operand of every infix node satisfies `LeftOK`. -/
def ParserLeftPrecedence : Prop :=
  ∀ (toks : Array Token) (file : String) (m : Module),
    parseTokens toks file = .ok m → Module.Every LeftLocal (fun _ => True) m

/-- (2b) The other operands satisfy `AboveOK`. -/
def ParserOperandPrecedence : Prop :=
  ∀ (toks : Array Token) (file : String) (m : Module),
    parseTokens toks file = .ok m → Module.Every AboveLocal (fun _ => True) m

/-- (3) The items of every bulleted list lie right of the bullet. -/
def ParserBulletColumns : Prop :=
  ∀ (toks : Array Token) (file : String) (m : Module),
    parseTokens toks file = .ok m → Module.Every BulletLocal (fun _ => True) m

end TlaFrontend
