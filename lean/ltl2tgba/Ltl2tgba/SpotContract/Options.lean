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
* `-D`/`--deterministic`: prefer a deterministic automaton.  For the
  acceptance types above this is a preference only (Spot's man page:
  "combine with --generic to be sure to obtain a deterministic
  automaton"), so it adds no requirement; with parity acceptance and
  monitors (below) Spot determinizes, and the automaton must be
  deterministic.  (`-D` with `-G` is rejected on the command line.)
* `-G`/`--generic`: any acceptance condition (`AccCond`); without it, or
  with `buchi`, the acceptance is generalized Büchi, except for parity
  output.  (On Spot's command line the last of `-G`, `-b`, `-B`, `--tgba`,
  `-P`, `-p`, `-M` wins.)
* `-P`/`--parity[=…]`: parity acceptance (`AccCond.parity`), of the kind
  (min or max) and style (odd or even) the argument asks for, any when it
  does not say; `-p`/`--colored-parity[=…]` also asks for a colored
  automaton (`Aut.Colored`).  With `-D` the automaton is deterministic, as
  Spot guarantees for parity output.  `buchi`, `generic` and `monitor`
  take precedence over `parity` (`Options.parityOut`).
* `-M`/`--monitor`: a monitor, whose language is the safety closure of
  the models (`Spec/Safety.lean`) and whose acceptance is `t` (with `-C`
  the rejecting sink needs one acceptance set, as in Spot); with `-D` it is
  deterministic.

Except with `-M`, the automaton accepts exactly the models of the
(possibly negated) formula.  Options that only change optimisation effort (`--low`,
`--high`, `--small`, `--any`, …) are accepted and change nothing here.
-/

import Ltl2tgba.Spec.LTL
import Ltl2tgba.Spec.Omega
import Ltl2tgba.Spec.Safety

namespace Ltl2tgba

/-- The options that shape the automaton. -/
structure Options where
  buchi : Bool := false
  stateBased : Bool := false
  complete : Bool := false
  negate : Bool := false
  deterministic : Bool := false
  generic : Bool := false
  /-- `-P`, `-p`: parity acceptance. -/
  parity : Bool := false
  /-- With `parity`: `some true` for `max`, `some false` for `min`,
  `none` for either. -/
  parityMax : Option Bool := none
  /-- With `parity`: `some true` for `odd`, `some false` for `even`,
  `none` for either. -/
  parityOdd : Option Bool := none
  /-- `-p`: a colored parity automaton. -/
  colored : Bool := false
  /-- `-M`: a monitor. -/
  monitor : Bool := false
  deriving Repr, Inhabited

/-- Parity acceptance is asked for, and not overridden by `buchi`,
`generic` or `monitor`. -/
def Options.parityOut (o : Options) : Bool :=
  o.parity && !o.buchi && !o.generic && !o.monitor

/-- The formula that is translated. -/
def Options.input (o : Options) (φ : LTL) : LTL :=
  if o.negate then .not φ else φ

/-- `A` is a correct output of `ltl2tgba` with options `o` on `φ`. -/
def Fulfils (o : Options) (φ : LTL) (A : Aut) : Prop :=
  A.WellFormed ∧
  (o.monitor = false → ∀ w, A.Accepts w ↔ Models (o.input φ) w) ∧
  (o.buchi = true → A.numSets = 1) ∧
  (o.stateBased = true → A.stateBased = true) ∧
  (o.complete = true → A.Complete) ∧
  ((o.generic = false ∧ o.parityOut = false) ∨ o.buchi = true →
    A.acc = AccCond.genBuchi A.numSets) ∧
  (o.parityOut = true →
    ∃ max odd, (o.parityMax = none ∨ o.parityMax = some max) ∧
      (o.parityOdd = none ∨ o.parityOdd = some odd) ∧
      A.acc = AccCond.parity max odd A.numSets) ∧
  (o.parityOut = true → o.colored = true → A.Colored) ∧
  (o.parityOut = true → o.deterministic = true → A.Deterministic) ∧
  (o.monitor = true →
    (∀ w, A.Accepts w ↔ SafetyClosure (Models (o.input φ)) w) ∧
    (o.complete = false → A.numSets = 0 ∧ A.acc = .t) ∧
    (o.deterministic = true → A.Deterministic))

end Ltl2tgba
