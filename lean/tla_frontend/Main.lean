import TlaFrontend

/-- The usage message. -/
def usage : String :=
  "usage: tlafe --show-parse FILE | --show-parse-locations FILE | --check FILE\n" ++
  "             --tokens [--expression] FILE\n" ++
  "             --parse-tokens [--locations] TOKFILE FILE\n" ++
  "             --check-scope-trees FILE.tree..."

/-- `tlafe`: the Lean version of the scanner, parser and scope check of the
TLA+ front-end of ebmc (see `README.md`). -/
def main (args : List String) : IO UInt32 :=
  match args with
  | ["--show-parse", f] => TlaFrontend.Cli.showParse f
  | ["--show-parse-locations", f] => TlaFrontend.Cli.showParseLocations f
  | ["--check", f] => TlaFrontend.Cli.check f
  | "--tokens" :: rest => TlaFrontend.Cli.tokens rest
  | "--parse-tokens" :: rest => TlaFrontend.Cli.parseTokens rest
  | "--check-scope-trees" :: files => TlaFrontend.Cli.checkScopeTrees files
  | _ => do
    IO.eprintln usage
    pure 1
