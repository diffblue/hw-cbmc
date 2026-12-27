/-
Module: Axiom audit

The headline theorems and their axioms.  Every line of output must mention
only `propext`, `Classical.choice` and `Quot.sound` (or no axioms at all).

This file is not part of the `TlaFrontend` library; check it with

    lake build && lake env lean Axioms.lean
-/

import TlaFrontend

#print axioms TlaFrontend.scanBytes_total
#print axioms TlaFrontend.scanBytes_props
#print axioms TlaFrontend.scan_props
#print axioms TlaFrontend.scanExpression_props
#print axioms TlaFrontend.identsNotReserved_false
#print axioms TlaFrontend.identTextsAt_false

#print axioms TlaFrontend.parser_total
#print axioms TlaFrontend.parser_left_precedence
#print axioms TlaFrontend.parser_operand_precedence
#print axioms TlaFrontend.parser_bullet_columns
#print axioms TlaFrontend.ParserExamples.label1Old_not_parsed
#print axioms TlaFrontend.ParserExamples.label3Old_not_parsed

#print axioms TlaFrontend.checkScopes_ok_iff
#print axioms TlaFrontend.checkScopes_error_violation
#print axioms TlaFrontend.wellScoped_iff_no_violation
#print axioms TlaFrontend.checkScopes_error_not_wellScoped
#print axioms TlaFrontend.Scope.Examples.okMod_wellScoped
#print axioms TlaFrontend.Scope.Examples.unknownMod_not_wellScoped
#print axioms TlaFrontend.Scope.Examples.rootMod_violation
#print axioms TlaFrontend.Scope.Examples.skipMod_not_checked
#print axioms TlaFrontend.Scope.Examples.shadowMod_not_wellScoped
#print axioms TlaFrontend.Scope.Examples.selfMod_violation
#print axioms TlaFrontend.Scope.Examples.dupDefMod_violation
#print axioms TlaFrontend.Scope.Examples.missingMod_violation
#print axioms TlaFrontend.Scope.Examples.extConflictMod_violation
#print axioms TlaFrontend.Scope.Examples.declTwiceMod_wellScoped
#print axioms TlaFrontend.Scope.Examples.implicitMod_wellScoped
#print axioms TlaFrontend.Scope.Examples.diamond_wellScoped

