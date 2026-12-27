/-
Module: Proofs of the parser properties

The theorems of `Spec/Parser.lean`.  The parser carries the invariants of
its nodes in their types (`SNode` in `Impl/ParserBase.lean`), established
by the node constructors of `Impl/ParserPrec.lean`, from the stop facts
returned by `exprR`, `prefixR` and `primaryR` (`Impl/Parser.lean`); here
they are read off the result.
-/
import TlaFrontend.Spec.Parser

namespace TlaFrontend

open Parser

/-- The invariants of the nodes of a successful parse. -/
theorem parseTokens_every {toks : Array Token} {file : String} {m : Module}
    (h : parseTokens toks file = .ok m) :
    Module.Every (NP (mkCtx toks file) none) (DQ none) m := by
  unfold parseTokens at h
  split at h
  · cases h
  · rename_i s _
    cases h
    exact s.property

/-- (1) Totality. -/
theorem parser_total : ParserTotal := by
  intro toks file
  unfold parseTokens
  split
  · rename_i e _
    exact Or.inr ⟨e.val, rfl, e.property⟩
  · rename_i s _
    exact Or.inl ⟨s.val, rfl⟩

/-- (2a) Precedence of left operands. -/
theorem parser_left_precedence : ParserLeftPrecedence := by
  intro toks file m h
  exact Module.Every.mono (fun _ hn => hn.1) (fun _ _ => trivial)
    (parseTokens_every h)

/-- (2b) Precedence of the other operands. -/
theorem parser_operand_precedence : ParserOperandPrecedence := by
  intro toks file m h
  exact Module.Every.mono (fun _ hn => hn.2.1) (fun _ _ => trivial)
    (parseTokens_every h)

/-- (3) The column rule of bulleted lists. -/
theorem parser_bullet_columns : ParserBulletColumns := by
  intro toks file m h
  exact Module.Every.mono (fun _ hn => hn.2.2.1) (fun _ _ => trivial)
    (parseTokens_every h)

end TlaFrontend

/-! ## Examples (anti-vacuity)

The trees that the parser built before labels were checked, for
`x == a = l :: b = c` (`test/inputs/parser/label1.tla`) and
`x == - l :: a + b` (`label3.tla`), violate `AboveLocal`; hence by
`parser_operand_precedence` no token array parses to them.  (The parser
now rejects both inputs, as SANY does.) -/

namespace TlaFrontend.ParserExamples

/-- An identifier node. -/
def ident (n : String) (l c : Nat) : Node := .mk .ident n [] l c false []

/-- A module `name` with the single definition `x == body`. -/
def oneDef (name : String) (body : Node) : Module :=
  { name, file := name ++ ".tla", line := 1,
    definitions := [.mk .operator "x" [] [] [body] false 2 1 "" []] }

/-- `a = (b = c)`, with `b = c` not parenthesized. -/
def label1Old : Module :=
  oneDef "label1" (.mk .infix "=" [ident "a" 2 6,
    .mk .infix "=" [ident "b" 2 15, ident "c" 2 19] 2 15 false []] 2 6 false [])

/-- `-(a + b)`, with `a + b` not parenthesized. -/
def label3Old : Module :=
  oneDef "label3" (.mk .pre "-." [.mk .infix "+" [ident "a" 2 13,
    ident "b" 2 17] 2 13 false []] 2 6 false [])

/-- The old tree of `label1.tla` violates the precedence of right operands. -/
theorem label1Old_violates :
    ¬Module.Every AboveLocal (fun _ => True) label1Old := by
  intro h
  have hd := h.1 _ (List.mem_singleton_self _)
  obtain ⟨po, hpo, hall⟩ := hd.2.2.1.1.1.1 rfl
  obtain ⟨py, hpy, hlt⟩ := hall _ (List.mem_singleton_self _) ⟨rfl, rfl⟩
  change infixPrec "=" = some po at hpo
  change infixPrec "=" = some py at hpy
  have h1 : infixPrec "=" = some ⟨5, 5, false⟩ := rfl
  rw [h1, Option.some.injEq] at hpo hpy
  subst hpo hpy
  exact Nat.lt_irrefl _ hlt

/-- The old tree of `label3.tla` violates the precedence of the operand of
a prefix operator. -/
theorem label3Old_violates :
    ¬Module.Every AboveLocal (fun _ => True) label3Old := by
  intro h
  have hd := h.1 _ (List.mem_singleton_self _)
  obtain ⟨pp, hpp, hall⟩ := hd.2.2.1.1.1.2 rfl
  obtain ⟨py, hpy, hlt⟩ := hall _ (List.mem_singleton_self _) ⟨rfl, rfl⟩
  change prefixPrec "-." = some pp at hpp
  change infixPrec "+" = some py at hpy
  have h1 : prefixPrec "-." = some ⟨12, 12, false⟩ := rfl
  have h2 : infixPrec "+" = some ⟨10, 10, true⟩ := rfl
  rw [h1, Option.some.injEq] at hpp
  rw [h2, Option.some.injEq] at hpy
  subst hpp hpy
  exact absurd hlt (by decide)

/-- No token array parses to the old tree of `label1.tla`. -/
theorem label1Old_not_parsed (toks : Array Token) (file : String) :
    parseTokens toks file ≠ .ok label1Old :=
  fun h => label1Old_violates (parser_operand_precedence toks file _ h)

/-- No token array parses to the old tree of `label3.tla`. -/
theorem label3Old_not_parsed (toks : Array Token) (file : String) :
    parseTokens toks file ≠ .ok label3Old :=
  fun h => label3Old_violates (parser_operand_precedence toks file _ h)

end TlaFrontend.ParserExamples
