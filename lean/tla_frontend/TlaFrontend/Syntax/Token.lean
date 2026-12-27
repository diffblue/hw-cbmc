/-
Module: Tokens

The tokens of the TLA+ scanner, `tla_tokent` in `src/tlalang/tla_scanner.h`:

    class tla_tokent
    {
    public:
      enum class kindt
      {
        IDENT, KEYWORD, NUMBER, STRING,
        OP,         // operators and punctuation
        DASHES,     // ---- (four or more)
        MODULE_END, // ==== (four or more)
        PROOF_STEP, // <1>, <2>3., <*>, <+>; proofs are not supported
        END_OF_FILE
      };
      kindt kind;
      std::string text;
      unsigned line, column;
      std::string annotation;
    };
-/

namespace TlaFrontend

/-- `tla_tokent::kindt`. -/
inductive TokenKind where
  | ident
  | keyword
  | number
  | string
  | op
  | dashes
  | moduleEnd
  | proofStep
  | endOfFile
  deriving DecidableEq, Repr, Inhabited

/-- The name of a token kind, as printed by the token dump (`--tokens`). -/
def TokenKind.name : TokenKind → String
  | .ident => "IDENT"
  | .keyword => "KEYWORD"
  | .number => "NUMBER"
  | .string => "STRING"
  | .op => "OP"
  | .dashes => "DASHES"
  | .moduleEnd => "MODULE_END"
  | .proofStep => "PROOF_STEP"
  | .endOfFile => "END_OF_FILE"

/-- `tla_tokent`.  `line` and `column` are 1-based; `text` is the canonical
text (e.g. `\land` is `/\`, a number is decimal, a string is unescaped);
`annotation` is the text of a `@type:` annotation in a comment directly before
the token, or empty. -/
structure Token where
  kind : TokenKind
  text : String
  line : Nat
  column : Nat
  annotation : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- `tla_tokent::is_op`. -/
def Token.isOp (t : Token) (s : String) : Bool :=
  t.kind == .op && t.text == s

/-- `tla_tokent::is_keyword`. -/
def Token.isKeyword (t : Token) (s : String) : Bool :=
  t.kind == .keyword && t.text == s

/-- An error with a location, `ebmc_errort` with a location and an exit code.
`exitCode` is 1 for syntax errors and 2 for unsupported constructs and
semantic errors, as in the C++. -/
structure Error where
  file : String
  line : Nat
  column : Nat
  message : String
  exitCode : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The message as ebmc prints it:
`file F line L column C: error: MESSAGE`. -/
def Error.render (e : Error) : String :=
  s!"file {e.file} line {e.line} column {e.column}: error: {e.message}"

end TlaFrontend
