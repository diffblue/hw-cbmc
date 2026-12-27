/-
Module: Command line of the scanner

`tlafe --tokens [--expression] FILE`: prints the tokens in the format of the
test tool `test/cpp/tokdump.cpp`, for comparison with the C++ scanner.
-/
import TlaFrontend.Impl.Scanner

namespace TlaFrontend.Cli

/-- The escaping of the token dump: `\`, tab and newline as `\\`, `\t`,
`\n`; the other characters as their bytes (see `encodeChar`). -/
def dumpText (s : String) : ByteArray :=
  s.toList.foldl (fun acc c =>
    let bs : List UInt8 :=
      if c == '\\' then [92, 92]
      else if c == '\t' then [92, 116]
      else if c == '\n' then [92, 110]
      else encodeChar c
    bs.foldl ByteArray.push acc) ByteArray.empty

/-- `tlafe --tokens [--expression] FILE`: prints the tokens like `tokdump`
(one line per token `KIND<TAB>line<TAB>column<TAB>text<TAB>annotation`, or
`ERROR<TAB>line<TAB>column<TAB>exit<TAB>message`). -/
def tokens (args : List String) : IO UInt32 := do
  let (expr, file) ← match args with
    | ["--expression", f] => pure (true, f)
    | [f] => pure (false, f)
    | _ => throw (IO.userError "usage: tlafe --tokens [--expression] FILE")
  let text ← IO.FS.readBinFile file
  let result :=
    if expr then scanExpression text file 1 1 else scan text file
  let out ← IO.getStdout
  let tab : ByteArray := ByteArray.empty.push 9
  let nl : ByteArray := ByteArray.empty.push 10
  match result with
  | .ok toks =>
    let mut buf := ByteArray.empty
    for t in toks do
      buf := buf ++ t.kind.name.toUTF8 ++ tab ++ (toString t.line).toUTF8 ++
        tab ++ (toString t.column).toUTF8 ++ tab ++ dumpText t.text ++ tab ++
        dumpText t.annotation ++ nl
    out.write buf
  | .error e =>
    out.write ("ERROR".toUTF8 ++ tab ++ (toString e.line).toUTF8 ++ tab ++
      (toString e.column).toUTF8 ++ tab ++ (toString e.exitCode).toUTF8 ++
      tab ++ dumpText e.message ++ nl)
  pure 0

end TlaFrontend.Cli
