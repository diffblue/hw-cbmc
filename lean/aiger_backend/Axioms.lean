/-
Module: Axiom audit for the AIGER backend proof
-/

import AigerBackend

-- Backend implementation correspondence.
#print axioms AigerBackend.liftTrace_isPrefix
#print axioms AigerBackend.projectTrace_isPrefix
#print axioms AigerBackend.liftTrace_isTrace
#print axioms AigerBackend.projectTrace_isTrace
#print axioms AigerBackend.outputValues_preserved
#print axioms AigerBackend.badAt_iff_propertyViolation
#print axioms AigerBackend.export_correct
#print axioms AigerBackend.export_badReachable_iff
#print axioms AigerBackend.CorrectExport.badReachable_iff
#print axioms AigerBackend.CorrectExport.safeModel_iff

-- Sanity checks for the state invariant constraints, the output-only
-- boundary, and dead ends.
#print axioms AigerBackend.Sanity.zeroTrace_isTrace
#print axioms AigerBackend.Sanity.connected_export_has_trace
#print axioms AigerBackend.Sanity.connected_export_inputs_agree
#print axioms AigerBackend.Sanity.output_only_serialization_is_ambiguous
#print axioms AigerBackend.Sanity.deadEnd_no_trace
#print axioms AigerBackend.Sanity.deadEnd_export_bad_reachable
#print axioms AigerBackend.Sanity.emptyModel_same_infinite_traces
#print axioms AigerBackend.Sanity.emptyModel_not_correct

-- AIGER front-end interpretation.
#print axioms AigerFrontend.sat_recurrent_iff
#print axioms AigerFrontend.sat_acceptance_iff
#print axioms AigerFrontend.sat_badProperty_iff
#print axioms AigerFrontend.sat_justiceProperty_iff
#print axioms AigerFrontend.explicit_bad_correct
#print axioms AigerFrontend.fairness_only_has_no_properties
#print axioms AigerFrontend.justice_disables_legacy_output_properties
#print axioms AigerFrontend.properties_eq
#print axioms AigerFrontend.properties_of_output_only
#print axioms AigerFrontend.properties_of_not_output_only
#print axioms AigerFrontend.sat_safety_properties_iff
#print axioms AigerFrontend.properties_correct
#print axioms AigerFrontend.model_satisfies_iff
#print axioms AigerFrontend.safeModel_implies_safe

-- Front-end anti-vacuity for the historical semantic bugs.
#print axioms AigerFrontend.Sanity.justice_polarity_matters
#print axioms AigerFrontend.Sanity.fairness_is_not_a_property
#print axioms AigerFrontend.Sanity.output_with_justice_is_observable
#print axioms AigerFrontend.Sanity.output_only_is_checked
