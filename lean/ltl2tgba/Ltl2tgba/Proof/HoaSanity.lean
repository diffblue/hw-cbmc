/-
Module: Proof — sanity checks of the HOA reader

`Hoa.read` (`Spec/Hoa.lean`) is the specification of what printed text
means, so it should read HOA as the format defines it, not only our
printer's output.  These checks run the reader (by evaluation, when the
library is built) on hand-written texts that our printer never writes:
comments, a `tool:` item, a state name, states listed out of order,
spaces around operators, precedence without parentheses, escapes in
strings; and they check that it rejects texts outside the subset it
reads (aliases, complemented sets, several start states, implicit
labels) and invalid ones (bounds, duplicate states, `--ABORT--`, a
missing `--END--`).  They are tests, not theorems.
-/

import Ltl2tgba.Spec.Hoa

namespace Ltl2tgba
namespace Hoa

/-- A text in HOA as another tool might write it. -/
def sample : String :=
  "HOA: v1\n/* a comment /* nested */ */\nStates: 2 Start: 0\nacc-name: Buchi\n" ++
  "Acceptance: 1 Inf(0)\nAP: 2 \"a\" \"b\\\"c\\\\\"\ntool: \"hand\" \"1.0\"\n" ++
  "properties: trans-labels explicit-labels\nproperties: state-acc\n--BODY--\n" ++
  "State: 1 \"s1\" {0}\n[t] 1\nState: 0\n[0 & !1] 0\n[1 | 0&1] 1 /* edge */\n--END--\n"

#guard (read sample).map (·.version) == some "v1"
#guard (read sample).map (·.name) == some none
#guard (read sample).map (·.properties) ==
  some ["trans-labels", "explicit-labels", "state-acc"]
#guard (read sample).map (·.aut.aps) == some ["a", "b\"c\\"]
#guard (read sample).map (·.aut.start) == some 0
#guard (read sample).map (·.aut.numSets) == some 1
#guard (read sample).map (·.aut.acc) == some (.inf 0)
#guard (read sample).map (·.aut.stateBased) == some true
#guard (read sample).map (·.aut.stateMarks) == some [[], [0]]
-- `!` binds tighter than `&`, which binds tighter than `|`
#guard (read sample).map (·.aut.edges) == some
  [[⟨0, .and (.ap 0) (.not (.ap 1)), []⟩, ⟨1, .or (.ap 1) (.and (.ap 0) (.ap 1)), []⟩],
   [⟨1, .tt, []⟩]]

/-- `sample` with one line replaced. -/
def sampleWith (old new : String) : String := sample.replace old new

-- the acceptance condition: precedence, parentheses, `t` and `f`
#guard (read (sampleWith "Inf(0)" "Fin(0)|Inf(0)&t")).map (·.aut.acc) ==
  some (.or (.fin 0) (.and (.inf 0) .t))
#guard (read (sampleWith "Inf(0)" "(Fin(0)|f)&Inf(0)")).map (·.aut.acc) ==
  some (.and (.or (.fin 0) .f) (.inf 0))
-- not read: complemented sets, aliases, several start states, implicit labels
#guard (read (sampleWith "Inf(0)" "Inf(!0)")).isNone
#guard (read (sampleWith "tool:" "Alias: @a 0\ntool:")).isNone
#guard (read (sampleWith "Start: 0" "Start: 0 Start: 1")).isNone
#guard (read (sampleWith "[t] 1" "1")).isNone
-- invalid: bounds, duplicate states, header items, structure
#guard (read (sampleWith "[t] 1" "[t] 2")).isNone
#guard (read (sampleWith "{0}" "{1}")).isNone
#guard (read (sampleWith "Inf(0)" "Inf(1)")).isNone
#guard (read (sampleWith "Start: 0" "Start: 2")).isNone
#guard (read (sampleWith "State: 1" "State: 0")).isNone
#guard (read (sampleWith "State: 1" "State: 2")).isNone
#guard (read (sampleWith "AP: 2" "AP: 3")).isNone
#guard (read (sampleWith "States: 2 " "")).isNone
#guard (read (sampleWith "HOA: v1" "HOA: v1 HOA: v1")).isNone
#guard (read (sampleWith "--END--" "")).isNone
#guard (read (sampleWith "--END--" "--ABORT--")).isNone
#guard (read (sample ++ "HOA: v1")).isNone
#guard (read (sampleWith "[0 & !1]" "[0 & & 1]")).isNone
#guard (read (sampleWith "[0 & !1]" "[(0 & 1]")).isNone
-- an unknown header item with an uppercase initial is rejected, a
-- lowercase one ignored
#guard (read (sampleWith "tool:" "Foo:")).isNone
#guard (read (sampleWith "tool:" "foo:")).isSome

end Hoa
end Ltl2tgba
