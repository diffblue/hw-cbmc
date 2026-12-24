/-
Module: Proofs — the bridge from `ltl2tgba` to the Büchi product encoding

ebmc runs `ltl2tgba --sba --complete --hoaf=1.1 f` (`ebmcArgs`), where the
text `f` is `ltl_sva_to_string` of the negated property, and reads the HOA
output back.  If the formula `φ` parsed from `f` is translated to `A` with
`Fulfils ebmcOptions φ A` (`translateWith_correct`), then the assumptions
of lean/buechi hold for the parsed automaton `hoat`, given two
assumptions about the code around the translator:

(i) `hoat = toHoa A`: printing `A` in HOA and parsing the text with
    `hoat::from_string` gives the automaton of `Impl/ToHoa.lean`;
(ii) on every path of the model, `φ` holds of the word of valuations of
    the path exactly when the property does not (`ltl_sva_to_string`
    and the atom map are faithful).

`buechi_assumptions` derives the four assumptions of lean/buechi
(`Spot.RecognizesNegation`, `Hoa.Complete`, a non-empty `Start:` list,
`Hoa.WellFormed`), and `ebmc_buechi_correct` then concludes lean/buechi's
end-to-end theorem `Hoa.instrumentation_correct_hoa` and the
successive-instrumentation theorem `Hoa.valid_lift_hoa_product_iff`.
-/

import Ltl2tgbaBuechi.Proof.ToHoa
import Ltl2tgbaBuechi.Proof.Command
import Buechi.Proof.Hoa

namespace Ltl2tgbaBuechi

open Ltl2tgba (Aut LTL Models Valuation Fulfils Tuning translateWith)
open Buechi (TransitionSystem Path IsPath Valid product systemPath)

variable {S : Type}

/-- The assumptions of lean/buechi hold for the HOA automaton of a correct
output of `ltl2tgba --sba --complete`, under assumptions (i) and (ii). -/
theorem buechi_assumptions (system : TransitionSystem S)
    (property : Path S → Prop) (val : S → Valuation) (φ : LTL) (A : Aut)
    (hoat : Buechi.Hoa.Automaton)
    (hA : Fulfils ebmcOptions φ A)
    (hparse : hoat = toHoa A)
    (hmeaning : ∀ path, IsPath system path →
      (Models φ (fun n => val (path n)) ↔ ¬ property path)) :
    Buechi.Spot.RecognizesNegation system
        (Buechi.Hoa.toAutomaton hoat (atomOf A.aps val)) property ∧
      Buechi.Hoa.Complete hoat (atomOf A.aps val) ∧
      hoat.start ≠ [] ∧
      Buechi.Hoa.WellFormed hoat := by
  subst hparse
  obtain ⟨hwf, hlang, h1, hsb, hacc, hc⟩ := fulfils_ebmcOptions φ A hA
  refine ⟨fun word hword => ?_, complete_toHoa A val hwf hc,
    start_toHoa_ne_nil A, wellFormed_toHoa A⟩
  exact (accepts_toHoa_iff A val hwf h1 hsb hacc word).trans
    ((hlang _).trans (hmeaning word hword))

/-- **ebmc's Büchi instrumentation with `ltl2tgba` is correct.**  For a
correct output `A` of `ltl2tgba` with ebmc's options on `φ`, under
assumptions (i) `hparse` and (ii) `hmeaning`:

* the property is valid iff the condition that `instrument_buechi` emits
  holds on every path of the product with the cleaned-up automaton
  (`Hoa.instrumentation_correct_hoa`);
* every property `next` is valid in the product iff it is valid in the
  model, so the next property can be instrumented on the product
  (`Hoa.valid_lift_hoa_product_iff`). -/
theorem ebmc_buechi_correct (system : TransitionSystem S)
    (property : Path S → Prop) (val : S → Valuation) (φ : LTL) (A : Aut)
    (hoat : Buechi.Hoa.Automaton)
    (hA : Fulfils ebmcOptions φ A)
    (hparse : hoat = toHoa A)
    (hmeaning : ∀ path, IsPath system path →
      (Models φ (fun n => val (path n)) ↔ ¬ property path)) :
    (Valid system property ↔
      ∀ path, IsPath (product system
          (Buechi.Hoa.toAutomaton (Buechi.Hoa.cleanup hoat) (atomOf A.aps val))) path →
        Buechi.Hoa.EncodedPath (Buechi.Hoa.cleanup hoat) (atomOf A.aps val) path) ∧
    ∀ next : Path S → Prop,
      Valid (product system
          (Buechi.Hoa.toAutomaton (Buechi.Hoa.cleanup hoat) (atomOf A.aps val)))
          (fun path => next (systemPath path)) ↔
        Valid system next := by
  obtain ⟨hspot, hc, hs, hwf⟩ :=
    buechi_assumptions system property val φ A hoat hA hparse hmeaning
  exact ⟨Buechi.Hoa.instrumentation_correct_hoa hoat (atomOf A.aps val) system property hwf hspot,
    fun next => Buechi.Hoa.valid_lift_hoa_product_iff hoat (atomOf A.aps val)
      system hs hc next⟩

/-- `ebmc_buechi_correct` for the automaton that the verified translator
returns, with any tuning: only (i) and (ii) remain as assumptions. -/
theorem ebmc_buechi_correct_of_translate (t : Tuning)
    (system : TransitionSystem S)
    (property : Path S → Prop) (val : S → Valuation) (φ : LTL) (A : Aut)
    (hoat : Buechi.Hoa.Automaton)
    (hrun : translateWith t ebmcOptions φ = .ok A)
    (hparse : hoat = toHoa A)
    (hmeaning : ∀ path, IsPath system path →
      (Models φ (fun n => val (path n)) ↔ ¬ property path)) :
    (Valid system property ↔
      ∀ path, IsPath (product system
          (Buechi.Hoa.toAutomaton (Buechi.Hoa.cleanup hoat) (atomOf A.aps val))) path →
        Buechi.Hoa.EncodedPath (Buechi.Hoa.cleanup hoat) (atomOf A.aps val) path) ∧
    ∀ next : Path S → Prop,
      Valid (product system
          (Buechi.Hoa.toAutomaton (Buechi.Hoa.cleanup hoat) (atomOf A.aps val)))
          (fun path => next (systemPath path)) ↔
        Valid system next :=
  ebmc_buechi_correct system property val φ A hoat
    (fulfils_of_translateWith t φ A hrun) hparse hmeaning

end Ltl2tgbaBuechi
