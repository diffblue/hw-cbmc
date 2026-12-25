/-
Module: Model of the abstraction and refinement steps

`bmc_cegart::initial_abstraction` makes visible the latches in the
combinational support of the property, the assumptions, the in-state
constraints and the transition constraints; `supp` is that list.

`bmc_cegart::refine` adds the latches in the combinational support of the
next-state functions of the visible latches (`deps l`), and reports that the
abstraction is precise when there is none that is not visible yet.  The C++
code uses `std::set`; lists with duplicates are just as good here, since
only membership matters.
-/

namespace Cegar

variable {L : Type} [DecidableEq L]

/-- `bmc_cegart::initial_abstraction` -/
def initialAbstraction (supp : List L) : List L := supp

/-- the latches that the next-state functions of the visible latches read,
and that are not visible -/
def newLatches (deps : L → List L) (V : List L) : List L :=
  (V.flatMap deps).filter (fun l => decide (l ∉ V))

/-- `bmc_cegart::refine`; `none` means that the visible latches are closed,
i.e., `refine` returns false -/
def refine (deps : L → List L) (V : List L) : Option (List L) :=
  match newLatches deps V with
  | [] => none
  | ls => some (V ++ ls)

end Cegar
