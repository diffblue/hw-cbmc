/-
Module: Axiom audit

The headline results are listed here so CI can reject `sorryAx` or any
non-standard trust assumption.  This file is deliberately outside the
`Buechi` library.
-/

import Buechi

-- General definitions and product correspondence.
#print axioms Buechi.isPath_product_iff
#print axioms Buechi.not_infinitelyOften_iff_eventuallyAlways_not

-- Implementation-independent specification.
#print axioms Buechi.every_path_lifts_to_complete_product
#print axioms Buechi.valid_lift_complete_product_iff
#print axioms Buechi.hasAcceptingProductPath_iff
#print axioms Buechi.product_emptiness_correct

-- EBMC-specific liveness/error decomposition.
#print axioms Buechi.canEnterError_yields_acceptingProductPath
#print axioms Buechi.implementationCondition_iff_noAcceptingProductPath
#print axioms Buechi.instrumentation_correct

-- From the HOA automaton to the product.
#print axioms Buechi.Hoa.errorStatesSound
#print axioms Buechi.Hoa.livenessSignal_iff
#print axioms Buechi.Hoa.errorSignal_iff
#print axioms Buechi.Hoa.encodedPath_iff
#print axioms Buechi.Hoa.cleanup_accepts_iff
#print axioms Buechi.Hoa.instrumentation_correct_hoa
#print axioms Buechi.Hoa.toAutomaton_complete
#print axioms Buechi.Hoa.valid_lift_hoa_product_iff

-- Anti-vacuity and the branching-time applicability boundary.
#print axioms Buechi.Sanity.acceptingLoop_errorStatesSound
#print axioms Buechi.Sanity.acceptingLoop_is_rejected
#print axioms Buechi.Sanity.pathFGNotLive_holds
#print axioms Buechi.Sanity.branchingAFAGNotLive_fails
#print axioms Buechi.Sanity.path_FG_does_not_imply_branching_AFAG
#print axioms Buechi.Sanity.loopHoa_not_complete_on_all_numbers
#print axioms Buechi.Sanity.loopHoa_toAutomaton_complete
