/-
Module: Spot contract — what `ltl2tgba` promises for its options

The supported options of Spot's `ltl2tgba` (`bin/ltl2tgba.cc`,
`bin/common_post.cc`) that change the automaton, and what each one
requires of the output:

* default (`--tgba`): generalized Büchi acceptance, on transitions;
* `-b`/`--buchi`: Büchi acceptance, i.e. exactly one acceptance set;
* `-S`/`--state-based-acceptance`: acceptance on states;
* `-B`/`--sba`: both of the above;
* `-C`/`--complete`: a complete automaton;
* `--negate`: translate the negation of the formula;
* `-D`/`--deterministic`: prefer a deterministic automaton.  For these
  acceptance types this is a preference only (Spot's man page: "combine
  with --generic to be sure to obtain a deterministic automaton"), so it
  adds no requirement.  (`-D` with `-G` is rejected on the command line.)
* `-G`/`--generic`: any acceptance condition (`AccCond`); without it, or
  with `buchi`, the acceptance is generalized Büchi.  (On Spot's command
  line the last of `-G`, `-b`, `-B`, `--tgba` wins.)

In every case the automaton accepts exactly the models of the (possibly
negated) formula.  Options that only change optimisation effort (`--low`,
`--high`, `--small`, `--any`, …) are accepted and change nothing here.
-/

import Ltl2tgba.Spec.LTL
import Ltl2tgba.Spec.Omega

namespace Ltl2tgba

/-- The options that shape the automaton. -/
structure Options where
  buchi : Bool := false
  stateBased : Bool := false
  complete : Bool := false
  negate : Bool := false
  deterministic : Bool := false
  generic : Bool := false
  deriving Repr, Inhabited

/-- The formula that is translated. -/
def Options.input (o : Options) (φ : LTL) : LTL :=
  if o.negate then .not φ else φ

/-- `A` is a correct output of `ltl2tgba` with options `o` on `φ`. -/
def Fulfils (o : Options) (φ : LTL) (A : Aut) : Prop :=
  A.WellFormed ∧
  (∀ w, A.Accepts w ↔ Models (o.input φ) w) ∧
  (o.buchi = true → A.numSets = 1) ∧
  (o.stateBased = true → A.stateBased = true) ∧
  (o.complete = true → A.Complete) ∧
  (o.generic = false ∨ o.buchi = true → A.acc = AccCond.genBuchi A.numSets)

end Ltl2tgba
