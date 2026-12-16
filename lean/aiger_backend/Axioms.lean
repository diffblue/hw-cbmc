/-
Module: Axiom audit for the AIGER backend proof
-/

import AigerBackend

-- General AIGER and netlist semantics.
#print axioms AigerBackend.isTrace_iff_isExportedTrace_of_invar_trivial

-- Implementation-independent specification consequences.
#print axioms AigerBackend.full_trace_lifts
#print axioms AigerBackend.target_trace_projects_to_full_trace

-- Backend implementation correspondence.
#print axioms AigerBackend.liftTrace_isTrace
#print axioms AigerBackend.projectTrace_isTrace
#print axioms AigerBackend.outputValues_preserved
#print axioms AigerBackend.badAt_iff_propertyViolation
#print axioms AigerBackend.export_correct

-- Anti-vacuity for the known exporter boundaries.
#print axioms AigerBackend.Sanity.zeroTrace_isExportedTrace
#print axioms AigerBackend.Sanity.constrainedNetlist_has_no_trace
#print axioms AigerBackend.Sanity.omitted_invariant_constraint_matters
#print axioms AigerBackend.Sanity.output_only_serialization_is_ambiguous

-- AIGER front-end interpretation.
#print axioms AigerFrontend.sat_recurrent_iff
#print axioms AigerFrontend.sat_acceptance_iff
#print axioms AigerFrontend.sat_badProperty_iff
#print axioms AigerFrontend.sat_justiceProperty_iff
#print axioms AigerFrontend.explicit_bad_correct
#print axioms AigerFrontend.fairness_only_has_no_properties
#print axioms AigerFrontend.justice_disables_legacy_output_properties

-- Front-end anti-vacuity for the historical semantic bugs.
#print axioms AigerFrontend.Sanity.justice_polarity_matters
#print axioms AigerFrontend.Sanity.fairness_is_not_a_property
#print axioms AigerFrontend.Sanity.output_with_justice_is_observable
