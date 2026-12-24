/-
Module: Axiom audit

The headline results are listed here so CI can reject `sorryAx` or any
non-standard trust assumption.  This file is deliberately outside the
`Ltl2tgbaBuechi` library.
-/

import Ltl2tgbaBuechi

-- The headline theorems.
#print axioms Ltl2tgbaBuechi.buechi_assumptions
#print axioms Ltl2tgbaBuechi.ebmc_buechi_correct
#print axioms Ltl2tgbaBuechi.ebmc_buechi_correct_of_translate

-- The command line.
#print axioms Ltl2tgbaBuechi.apply_sba_complete_opts
#print axioms Ltl2tgbaBuechi.apply_hoa_opts
#print axioms Ltl2tgbaBuechi.fulfils_ebmcOptions
#print axioms Ltl2tgbaBuechi.fulfils_of_translateWith

-- The HOA automaton `toHoa`.
#print axioms Ltl2tgbaBuechi.eval_toHoaLabel
#print axioms Ltl2tgbaBuechi.step_toHoa_iff
#print axioms Ltl2tgbaBuechi.accepting_toHoa_iff
#print axioms Ltl2tgbaBuechi.accepts_toHoa_iff
#print axioms Ltl2tgbaBuechi.complete_toHoa
#print axioms Ltl2tgbaBuechi.wellFormed_toHoa
#print axioms Ltl2tgbaBuechi.start_toHoa_ne_nil

-- Anti-vacuity.
#print axioms Ltl2tgbaBuechi.Sanity.loopAut_fulfils
#print axioms Ltl2tgbaBuechi.Sanity.property_false_refuted
#print axioms Ltl2tgbaBuechi.Sanity.property_true_proved
