/-
Module: Implementation — the HOA automaton that ebmc reads

`toHoa A` is the `Buechi.Hoa.Automaton` that ebmc's HOA parser
(`hoat::from_string`, src/temporal-logic/hoa.cpp) builds from the text that
`Aut.hoaLines` (lean/ltl2tgba, `Front/Print.lean`) prints for `A`:

    s!"Start: {A.start}",
    ...
    let body := (List.range A.numStates).flatMap fun q =>
      (s!"State: {q}" ++ marksStr (A.marksOf q)) ::
        (A.out q).map fun e => "[" ++ e.label.toHoa ++ "] " ++ toString e.dst ++ marksStr e.marks

States are numbered by position, a state is accepting (`is_accepting()`,
a non-empty `acc_sig`) when its marks are non-empty, every edge has a
single destination, and labels are translated constructor by constructor.
Edge marks are dropped: `Buechi.Hoa` does not read them, and with `--sba`
there are none (`Aut.WellFormed` for a state-based automaton).

That printing followed by parsing yields `toHoa A` is an assumption of the
bridge theorem (`Proof/Bridge.lean`); neither the printer nor the parser is
verified here.
-/

import Buechi.Impl.Hoa
import Ltl2tgba.Spec.Omega

namespace Ltl2tgbaBuechi

/-- A label of `ltl2tgba`, as the HOA parser reads it back. -/
def toHoaLabel : Ltl2tgba.Label → Buechi.Hoa.Label
  | .tt => .t
  | .ff => .f
  | .ap i => .ap i
  | .not a => .not (toHoaLabel a)
  | .and a b => .and (toHoaLabel a) (toHoaLabel b)
  | .or a b => .or (toHoaLabel a) (toHoaLabel b)

/-- An edge, with its single destination. -/
def toHoaEdge (e : Ltl2tgba.Edge) : Buechi.Hoa.Edge :=
  { label := toHoaLabel e.label, dest := e.dst }

/-- State `q` of `A`: its number, whether it carries a mark, its edges. -/
def toHoaState (A : Ltl2tgba.Aut) (q : Nat) : Buechi.Hoa.State :=
  { number := q
    accepting := !(A.marksOf q).isEmpty
    edges := (A.out q).map toHoaEdge }

/-- The HOA automaton of `A`: one `Start:` header and the states
`0 … numStates-1` in order. -/
def toHoa (A : Ltl2tgba.Aut) : Buechi.Hoa.Automaton :=
  { start := [A.start]
    body := (List.range A.numStates).map (toHoaState A) }

end Ltl2tgbaBuechi
