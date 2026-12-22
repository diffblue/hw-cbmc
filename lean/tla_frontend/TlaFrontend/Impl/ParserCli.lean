/-
Module: Command line of the parser

`tlafe --parse-tokens [--locations] TOKFILE FILE`: parses the tokens of
`TOKFILE` (a `tokdump` output for `FILE`) and prints the module as
`ebmc --show-parse` does, or, with `--locations`, as `parsedump` does.
Errors are printed as `parsedump` prints them; a scanner error of the
token file is printed as it is.
-/
import TlaFrontend.Impl.ParserModule
import TlaFrontend.Impl.TokenFile
import TlaFrontend.Impl.TreeLoc

namespace TlaFrontend.Cli

/-- `tlafe --parse-tokens [--locations] TOKFILE FILE`; `args` are the
arguments after `--parse-tokens`.  The exit code is 0, or that of the
error. -/
def parseTokens (args : List String) : IO UInt32 := do
  let (locations, rest) := match args with
    | "--locations" :: rest => (true, rest)
    | rest => (false, rest)
  match rest with
  | [tokFile, file] =>
    let bytes ← IO.FS.readBinFile tokFile
    let (text, utf8) := TokenFile.decode bytes
    let out ← IO.getStdout
    match TokenFile.parse text with
    | .scanError line =>
      out.write (TokenFile.encode (line ++ "\n") utf8)
      pure 1
    | .malformed msg =>
      IO.eprintln s!"{tokFile}: {msg}"
      pure 1
    | .tokens toks =>
      match TlaFrontend.parseTokens toks file with
      | .ok m =>
        out.write (TokenFile.encode
          (if locations then TreeLoc.module m else m.render) utf8)
        pure 0
      | .error e =>
        out.write (TokenFile.encode (TreeLoc.error e) utf8)
        pure e.exitCode.toUInt32
  | _ =>
    IO.eprintln "usage: tlafe --parse-tokens [--locations] TOKFILE FILE"
    pure 1

end TlaFrontend.Cli
