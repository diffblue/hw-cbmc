/-
Module: Implementation — how ebmc runs `ltl2tgba`

`ltl_to_buechi` (src/temporal-logic/ltl_to_buechi.cpp) runs

    auto run_result = run(
      "ltl2tgba",
      {"ltl2tgba", "--sba", "--complete", "--hoaf=1.1", string},
      "",
      hoa_stream,
      "");

where `string` is `ltl_sva_to_string` applied to the property that
`instrument_buechi` passes, which is already negated
(`not_exprt{property.normalized_expr}`).  So `ltl2tgba` is not asked to
negate.  `ebmcArgs` is that argument list without the program name, and
`ebmcOptions` the options it sets: `--sba` is Büchi acceptance on states,
`--complete` a complete automaton; `--hoaf=1.1` selects the output
format only.  `Proof/Command.lean` relates the two to `Cli.parse`.
-/

import Ltl2tgba.SpotContract.Options

namespace Ltl2tgbaBuechi

open Ltl2tgba

/-- The arguments `ltl_to_buechi` passes to `ltl2tgba`, after the program
name, for the formula text `formula`. -/
def ebmcArgs (formula : String) : List String :=
  ["--sba", "--complete", "--hoaf=1.1", formula]

/-- The options that `ebmcArgs` sets: Büchi acceptance, on states, and a
complete automaton; everything else at its default. -/
def ebmcOptions : Options :=
  { buchi := true, stateBased := true, complete := true }

end Ltl2tgbaBuechi
