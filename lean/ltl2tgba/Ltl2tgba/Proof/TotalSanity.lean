/-
Module: Proofs — the termination bounds are not vacuous

The bounds of `Proof/Total.lean` on concrete formulas, checked by the
kernel (`decide +kernel`): the tableau bound and `coreFits` on formulas
in negation normal form with and without SEREs, `totalFits` on `G F a`,
so that `translate_total_correct` gives a correct automaton for it
(also with `-b`), the
derivative bound and the answer of the liveness search on a SERE.

The kernel cannot evaluate the simplifier on every formula, so
`totalFits` on further LTL formulas is checked by evaluation (`#guard`),
which proves nothing but shows the bounds hold and fail where expected.
-/

import Ltl2tgba.Proof.Total

namespace Ltl2tgba

namespace Sanity

/-- `G F a`. -/
def gfa : LTL := .always (.eventually (.ap "a"))

/-- `G (!p0 | F p1)` in negation normal form: `false R (!p0 | (true U p1))`. -/
def respN : Nnf := .R .ff (.or (.lit 0 false) (.U .tt (.lit 1 true)))

/-- The SERE `p0[*];p1`. -/
def r1 : NSere := .concat (.star (.atom (Bdd.lit 0 true)) 0 none) (.atom (Bdd.lit 1 true))

/-- `{p0[*];p1}<>-> p1`. -/
def starN : Nnf := .econcat false r1 (.lit 1 true)

/-- `{p0[*];p1}[]-> p1`. -/
def ustarN : Nnf := .uconcat r1 (.lit 1 true)

example : NSere.dcSize r1 = 6 := by decide +kernel
example : r1.isLive.isSome = true := isLive_isSome_of_dc r1 r1 (self_mem_dc r1) (by decide +kernel)
example : (extS r1).length = 4 ∧ extOk r1 = true := by decide +kernel

-- without SEREs: 2 ^ 6 sorted lists of obligations
example : (stateCands respN).length = 6 ∧ tabBound respN = 64 := by decide +kernel
example : coreFits respN = true := by decide +kernel
-- with SEREs: lists without duplicates of the 9 possible obligations
example : (stateCands starN).length = 9 ∧ tabBound starN = 986410 := by decide +kernel
example : coreFits starN = true := by decide +kernel
example : coreFits ustarN = true := by decide +kernel

example : totalFits {} gfa = true := by decide +kernel
example : totalFits { buchi := true } gfa = true := by decide +kernel

/-- The translator gives a correct automaton for `G F a`. -/
theorem gfa_total : ∃ A, translate {} gfa = .ok A ∧ Fulfils {} gfa A :=
  translate_total_correct {} {} gfa rfl rfl rfl rfl (by decide +kernel)

/-- The same with `-b`. -/
theorem gfa_total_buchi :
    ∃ A, translate { buchi := true } gfa = .ok A ∧ Fulfils { buchi := true } gfa A :=
  translate_total_correct {} _ gfa rfl rfl rfl rfl (by decide +kernel)

/-- `G (a -> F b)`. -/
def resp : LTL := .always (.implies (.ap "a") (.eventually (.ap "b")))

/-- `F (p0 & F (p1 & … F pn))`. -/
def nestedF : Nat → LTL
  | 0 => .eventually (.ap "p0")
  | n + 1 => .eventually (.and (.ap s!"p{n + 1}") (nestedF n))

/-- `{a[*];b}<>-> b`. -/
def starEx : LTL :=
  .econcat (.concat (.star (.bool (.ap "a")) 0 none) (.bool (.ap "b"))) (.ap "b")

#guard totalFits {} resp
#guard totalFits { complete := true, deterministic := true, negate := true } resp
#guard totalFits { buchi := true, complete := true } resp
#guard totalFits {} starEx
#guard totalFits {} (nestedF 8)
-- the bound grows with the closure: 2 ^ 42 states are not excluded
#guard !totalFits {} (nestedF 20)

end Sanity

end Ltl2tgba
