/-
Module: Proofs — the options of ebmc's command line

`ebmcOptions` are the options that `ltl2tgba` sees for `ebmcArgs`:

* proved: the actions of `--sba` and then `--complete`, applied to the
  default configuration, give `ebmcOptions`
  (`apply_sba_complete_opts`), and the action of `--hoaf=…` does not
  change the options (`apply_hoa_opts`);
* checked by evaluation at build time (`#guard`, like a unit test, not
  a theorem): `Cli.parse (ebmcArgs f)` maps the three option strings to
  those actions, so that it succeeds with options `ebmcOptions`, the
  formula `f` as the only source, HOA 1.1 output and no
  `--redirect-sinks`.  The string functions of Lean core that `Cli.parse`
  uses (`String.splitOn`, `String.startsWith`, `String.all`) are defined
  by well-founded recursion and do not reduce in the kernel, so `decide`
  cannot prove this, and proofs by compiled evaluation are not allowed.

`fulfils_ebmcOptions` unpacks the Spot contract `Fulfils` for these
options, and `fulfils_of_translateWith` gets it from the translator
(`translateWith_correct`), for any tuning, as `Main` runs it.
-/

import Ltl2tgbaBuechi.Impl.Command
import Ltl2tgba.Front.Cli
import Ltl2tgba.Proof.Pipeline

namespace Ltl2tgbaBuechi

open Ltl2tgba

/-- `--sba` and then `--complete`, from the default configuration, set
exactly `ebmcOptions`. -/
theorem apply_sba_complete_opts :
    (do
      let c ← Cli.apply {} "--sba" .sba none
      Cli.apply c "--complete" .complete none).map (fun c : Cli.Config => c.opts) =
      .ok ebmcOptions := rfl

/-- `--hoaf=…` only selects the output format. -/
theorem apply_hoa_opts (c c' : Cli.Config) (display : String)
    (arg : Option String) (h : Cli.apply c display .hoa arg = .ok c') :
    c'.opts = c.opts := by
  cases arg with
  | none => simp only [Cli.apply, Except.ok.injEq] at h; rw [← h]
  | some a =>
    simp only [Cli.apply] at h
    revert h
    generalize (if a.startsWith "1.1" = true then (true, a.drop 3)
      else if a.startsWith "1" = true then (false, a.drop 1)
      else (c.hoa11, a.toSlice)) = p
    intro h
    split at h
    · simp only [Except.ok.injEq] at h; rw [← h]
    · cases h

/-- All option fields of two option records agree (for the check below;
`Options` has no decidable equality). -/
def sameOptions (o o' : Options) : Bool :=
  o.buchi == o'.buchi && o.stateBased == o'.stateBased &&
  o.complete == o'.complete && o.negate == o'.negate &&
  o.deterministic == o'.deterministic && o.generic == o'.generic &&
  o.parity == o'.parity && o.parityMax == o'.parityMax &&
  o.parityOdd == o'.parityOdd && o.colored == o'.colored &&
  o.monitor == o'.monitor

/-- `Cli.parse (ebmcArgs f)` succeeds with options `ebmcOptions`, `f` as
the only formula, HOA 1.1 output and no sink redirection. -/
def parsesAsEbmc (f : String) : Bool :=
  match Cli.parse (ebmcArgs f) with
  | .ok c =>
      sameOptions c.opts ebmcOptions && c.hoa11 && !c.redirectSinks &&
        !c.help && !c.version &&
        match c.sources with
        | [.arg t] => t == f
        | _ => false
  | .error _ => false

-- Formulas in the form `ltl_sva_to_string` prints them.
#guard parsesAsEbmc "!G a0"
#guard parsesAsEbmc "!(G(a0 -> F a1))"
#guard parsesAsEbmc "!({a0 ; a1[*]} []-> X a2)"
#guard parsesAsEbmc "!(\"a.b\" U (a0 & !a1))"
-- The check can fail: an argument starting with `-` is an option.
#guard !parsesAsEbmc "--negate"

/-- **The Spot contract for ebmc's options**: a well-formed automaton
that accepts exactly the models of `φ` (no negation is asked for), with
one acceptance set, acceptance on states, acceptance `Inf(0)` and every
state complete. -/
theorem fulfils_ebmcOptions (φ : LTL) (A : Aut) (h : Fulfils ebmcOptions φ A) :
    A.WellFormed ∧ (∀ w, A.Accepts w ↔ Models φ w) ∧ A.numSets = 1 ∧
      A.stateBased = true ∧ A.acc = .genBuchi A.numSets ∧ A.Complete := by
  obtain ⟨hwf, hlang, hb, hsb, hc, hgb, -⟩ := h
  exact ⟨hwf, hlang rfl, hb rfl, hsb rfl, hgb (Or.inr rfl), hc rfl⟩

/-- What the translator returns for ebmc's options fulfils the contract,
for every tuning; `Main` runs `translateWith` with the tuning of
`--redirect-sinks`, which ebmc does not pass. -/
theorem fulfils_of_translateWith (t : Tuning) (φ : LTL) (A : Aut)
    (h : translateWith t ebmcOptions φ = .ok A) : Fulfils ebmcOptions φ A :=
  translateWith_correct t ebmcOptions φ A h

end Ltl2tgbaBuechi
