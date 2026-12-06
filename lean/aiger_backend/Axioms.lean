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
