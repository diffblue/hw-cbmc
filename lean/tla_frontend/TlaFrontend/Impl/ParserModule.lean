/-
Module: TLA+ parser, modules

The module level of `src/tlalang/tla_parser.cpp`: `parse_module`,
`parse_unit`, `parse_declarations`, `parse_theorem`, `parse_instance`, and
`tla_parse` on a token array (`TlaFrontend.parseTokens`).

At the module level the `limits` stack is empty (`lim = none`) and the
depth is 0 (the budget is `max_depth = 400`).
-/
import TlaFrontend.Impl.Parser

namespace TlaFrontend.Parser

/-- `max_depth`. -/
def maxDepth : Nat := 400

/-- The module being built, with the invariants of its nodes. -/
structure MAcc (c : Ctx) where
  name : String
  line : Nat
  extends_ : Array String := #[]
  constants : Array Declaration := #[]
  variables : Array Declaration := #[]
  definitions : Array (SDef c none) := #[]
  assumptions : Array {a : Assumption // Node.Every (NP c none) (DQ none) a.expr} :=
    #[]
  instances :
    Array {x : Instance // Node.EverySubst (NP c none) (DQ none) x.substitutions} :=
    #[]
  namedInstances : Array (SDef c none) := #[]

/-- `add_definition`: named instances are kept apart. -/
def MAcc.addDef {c : Ctx} (a : MAcc c) (d : SDef c none) : MAcc c :=
  if d.val.kind == .inst then { a with namedInstances := a.namedInstances.push d }
  else { a with definitions := a.definitions.push d }

/-- A member of a list of values of a subtype satisfies the property. -/
theorem mem_map_val {α : Type} {p : α → Prop} {l : List {x // p x}} {x : α}
    (h : x ∈ l.map Subtype.val) : p x := by
  simp only [List.mem_map] at h
  obtain ⟨y, _, rfl⟩ := h
  exact y.property

/-- The module, with the invariants of all its nodes. -/
def MAcc.toModule {c : Ctx} (a : MAcc c) :
    {m : Module // Module.Every (NP c none) (DQ none) m} :=
  ⟨{ name := a.name, file := c.file, line := a.line,
     extends_ := a.extends_.toList, constants := a.constants.toList,
     variables := a.variables.toList,
     definitions := a.definitions.toList.map Subtype.val,
     assumptions := a.assumptions.toList.map Subtype.val,
     instances := a.instances.toList.map Subtype.val,
     namedInstances := a.namedInstances.toList.map Subtype.val },
   ⟨fun _ h => mem_map_val h, fun _ h => mem_map_val h,
    fun _ h => mem_map_val (p := fun (a : Assumption) => Node.Every (NP c none) (DQ none) a.expr) h,
    fun _ h => mem_map_val
      (p := fun (x : Instance) => Node.EverySubst (NP c none) (DQ none) x.substitutions) h⟩⟩

/-- `parse_declarations(dest, is_constant)`. -/
def declLoop (c : Ctx) (isConst : Bool) (acc : Array Declaration) (i : Nat) :
    Res (Array Declaration) i :=
  let t := peekAt c none i
  if hk : t.kind = .ident then
    have : i < c.toks.size := peekAt_lt (ne_eof_of_ident hk)
    let u := peekAt c none (i + 1)
    if isConst && u.isOp "(" then .error (unsupErr c t "operator constants")
    else if isConst && (infixPrec u.text).isSome then
      .error (unsupErr c t "operator constants")
    else
      let acc' := acc.push
        { name := t.text, line := t.line, column := t.column,
          typeAnnotation := t.annotation }
      if u.isOp "," then Res.lift (by omega) (declLoop c isConst acc' (i + 2))
      else .ok (acc', ⟨i + 1, by omega⟩)
  else if isConst && t.isOp "_" then .error (unsupErr c t "operator constants")
  else .error (unexpectedErr c t)
termination_by c.toks.size - i

/-- The names of `EXTENDS`, after `EXTENDS`. -/
def extendsLoop (c : Ctx) (acc : Array String) (i : Nat) : Res (Array String) i :=
  let t := peekAt c none i
  if hk : t.kind = .ident then
    have : i < c.toks.size := peekAt_lt (ne_eof_of_ident hk)
    if (peekAt c none (i + 1)).isOp "," then
      Res.lift (by omega) (extendsLoop c (acc.push t.text) (i + 2))
    else .ok (acc.push t.text, ⟨i + 1, by omega⟩)
  else .error (unexpectedErr c t)
termination_by c.toks.size - i

/-- The skipping of `ASSUME ... PROVE` in `parse_theorem`:

    while(depth != 0)
    {
      const auto &t = raw_peek();
      if(t.kind == tla_tokent::kindt::END_OF_FILE)
        error(start, "syntax error, ASSUME without PROVE");
      if(t.is_keyword("ASSUME")) depth++;
      else if(t.is_keyword("PROVE")) depth--;
      index++;
    } -/
def assumeSkip (c : Ctx) (start : Token) (depth : Nat) (i : Nat) : Res Unit i :=
  if depth = 0 then .ok ((), ⟨i, Nat.le_refl _⟩)
  else
    let t := rawPeek c i
    if hk : t.kind = .endOfFile then
      .error (synErr c start "syntax error, ASSUME without PROVE")
    else
      have : i < c.toks.size := rawPeek_lt hk
      let depth' := if t.isKeyword "ASSUME" then depth + 1
        else if t.isKeyword "PROVE" then depth - 1 else depth
      Res.lift (by omega) (assumeSkip c start depth' (i + 1))
termination_by c.toks.size - i

/-- `at_proof_keyword`. -/
def atProofKeyword (t : Token) : Bool :=
  t.isKeyword "PROOF" || t.isKeyword "BY" || t.isKeyword "OBVIOUS" ||
    t.isKeyword "OMITTED" || t.isKeyword "QED" || t.kind == .proofStep

/-- `parse_theorem`, after `THEOREM` etc.  The statement is parsed, but
ignored, as by TLC. -/
def theoremRest (c : Ctx) : P Unit := do
  let r0 ← rawPeekP c 0
  let r1 ← rawPeekP c 1
  if r0.kind == .ident && r1.isOp "==" then do
    skip c none
    skip c none
  let u ← peek c none
  if u.val.isKeyword "ASSUME" then do
    skip c none
    assumeSkip c u.val 1
  let _ ← parseExpr c maxDepth none
  let r ← rawPeekP c 0
  if atProofKeyword r then fail (unsupErr c r "proofs")

/-- `parse_instance`, after `INSTANCE` (the token `t`). -/
def instanceRest (c : Ctx) (isLocal : Bool) (t : Token) :
    P {x : Instance // Node.EverySubst (NP c none) (DQ none) x.substitutions} := do
  let name ← expectIdent c none
  let subs ← substitutions c maxDepth none
  pure ⟨{ module := name.val.text, isLocal, line := t.line, column := t.column,
          substitutions := subs.toList.map fun s => (s.1, s.2.val) },
    everySubst_vals subs.toList⟩

/-- `parse_unit`, after its first token `t` (which every successful branch
consumes first). -/
def unitRest (c : Ctx) (a : MAcc c) (t : Token) : P (MAcc c) :=
  match t.kind with
  | .dashes => do
    let u ← peek c none
    if u.val.isKeyword "MODULE" then fail (unsupErr c t "nested modules")
    else pure a
  | .ident => do
    let df ← defRest c maxDepth none false t trivial
    pure (a.addDef df)
  | .keyword =>
    let kw := t.text
    if kw == "EXTENDS" then do
      let names ← extendsLoop c #[]
      pure { a with extends_ := a.extends_ ++ names }
    else if kw == "CONSTANT" || kw == "CONSTANTS" then do
      let ds ← declLoop c true #[]
      pure { a with constants := a.constants ++ ds }
    else if kw == "VARIABLE" || kw == "VARIABLES" then do
      let ds ← declLoop c false #[]
      pure { a with variables := a.variables ++ ds }
    else if kw == "ASSUME" || kw == "ASSUMPTION" || kw == "AXIOM" then do
      let r0 ← rawPeekP c 0
      let r1 ← rawPeekP c 1
      let name ← if r0.kind == .ident && r1.isOp "==" then do
          let n ← expectIdent c none
          skip c none
          pure n.val.text
        else pure ""
      let e ← parseExpr c maxDepth none
      let x : {a : Assumption // Node.Every (NP c none) (DQ none) a.expr} :=
        ⟨{ name, expr := e.val, line := t.line, column := t.column }, e.property⟩
      pure { a with assumptions := a.assumptions.push x }
    else if kw == "THEOREM" || kw == "LEMMA" || kw == "PROPOSITION" ||
        kw == "COROLLARY" then do
      theoremRest c
      pure a
    else if kw == "LOCAL" then do
      let u ← peek c none
      if u.val.isKeyword "INSTANCE" then do
        skip c none
        let x ← instanceRest c true u.val
        pure { a with instances := a.instances.push x }
      else if u.val.kind == .ident then do
        skip c none
        let df ← defRest c maxDepth none true u.val trivial
        pure (a.addDef df)
      else fail (unexpectedErr c u.val)
    else if kw == "INSTANCE" then do
      let x ← instanceRest c false t
      pure { a with instances := a.instances.push x }
    else if kw == "RECURSIVE" then fail (unsupErr c t "RECURSIVE")
    else if kw == "USE" || kw == "HIDE" || kw == "PROOF" || kw == "BY" ||
        kw == "OBVIOUS" || kw == "OMITTED" || kw == "QED" then
      fail (unsupErr c t "proofs")
    else if kw == "MODULE" then fail (unsupErr c t "nested modules")
    else fail (unexpectedErr c t)
  | _ =>
    if t.isOp "-" || t.isOp "~" then fail (unsupErr c t "prefix operator definitions")
    else if t.kind == .proofStep then fail (unsupErr c t "proofs")
    else fail (unexpectedErr c t)

/-- The loop of `parse_module`, up to `====`. -/
def unitsLoop (c : Ctx) (a : MAcc c) (i : Nat) : Res (MAcc c) i :=
  let t := peekAt c none i
  if t.kind = .moduleEnd then .ok (a, ⟨i, Nat.le_refl _⟩)
  else if hk : t.kind = .endOfFile then
    .error (synErr c t "syntax error, missing `===='")
  else
    have : i < c.toks.size := peekAt_lt hk
    match unitRest c a t (i + 1) with
    | .error e => .error e
    | .ok (a', ⟨j, hj⟩) => Res.lift (by omega) (unitsLoop c a' j)
termination_by c.toks.size - i

/-- `parse_module`. -/
def parseModule (c : Ctx) : P (MAcc c) := do
  let header ← peek c none
  skip c none
  if header.val.kind != .dashes then fail (unexpectedErr c header.val)
  else do
    expectKeyword c none "MODULE"
    let name ← expectIdent c none
    let u ← peek c none
    if u.val.kind != .dashes then fail (unexpectedErr c u.val)
    else do
      skip c none
      unitsLoop c { name := name.val.text, line := header.val.line }

/-- The context of a token array: beyond its end, the last token if it is
an `END_OF_FILE` token, otherwise an `END_OF_FILE` token after it. -/
def mkCtx (toks : Array Token) (file : String) : Ctx :=
  match toks.back? with
  | some t =>
    if h : t.kind = .endOfFile then ⟨toks, file, t, h⟩
    else ⟨toks, file,
      { kind := .endOfFile, text := "end of file", line := t.line,
        column := t.column }, rfl⟩
  | none => ⟨toks, file,
      { kind := .endOfFile, text := "end of file", line := 1, column := 1 }, rfl⟩

/-- `tla_parse` on the tokens, with the invariants of the nodes of the
module. -/
def parseTokensS (toks : Array Token) (file : String) :
    Except Err {m : Module // Module.Every (NP (mkCtx toks file) none) (DQ none) m} :=
  match parseModule (mkCtx toks file) 0 with
  | .error e => .error e
  | .ok (a, _) => .ok a.toModule

end TlaFrontend.Parser

namespace TlaFrontend

/-- `tla_parse` after scanning: the module of a token array (as produced by
`tla_scan`), or the error of the parser. -/
def parseTokens (tokens : Array Token) (file : String) : Except Error Module :=
  match Parser.parseTokensS tokens file with
  | .error e => .error e.val
  | .ok m => .ok m.val

end TlaFrontend
