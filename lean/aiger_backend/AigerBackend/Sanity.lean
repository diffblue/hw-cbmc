/-
Module: AIGER exporter anti-vacuity checks

Nothing in the correctness theorem depends on this module.  The examples
below show that both explicit boundary hypotheses are load-bearing:
`netlist.constraints` is not serialized, and an output-only file is ambiguous
with the legacy AIGER 1.0 convention that treats outputs as bad properties.
-/

import AigerBackend.Implementation

namespace AigerBackend
namespace Sanity

/-- A netlist whose only restriction is an impossible invariant constraint. -/
def constrainedNetlist : Netlist where
  latchNext _ := none
  initial _ := True
  invarConstraint _ := False
  transitionConstraint _ := True
  assumptions _ := True
  outputs := []
  properties := []

/-- A concrete all-false trace. -/
def zeroTrace : Trace := fun _ _ => false

/-- The serialized subset admits the trace because it omits the invariant
constraint. -/
theorem zeroTrace_isExportedTrace :
    IsExportedTrace constrainedNetlist zeroTrace := by
  exact ⟨True.intro, fun _ _ _ h => by simp [constrainedNetlist] at h,
    fun _ => True.intro, fun _ => True.intro⟩

/-- The full netlist semantics rejects every trace. -/
theorem constrainedNetlist_has_no_trace :
    ¬ ∃ trace, IsTrace constrainedNetlist trace := by
  rintro ⟨trace, _, _, hInvariant, _⟩
  exact hInvariant 0

/-- Consequently, dropping a nontrivial `netlist.constraints` changes the
trace language; the backend theorem cannot remove its explicit hypothesis. -/
theorem omitted_invariant_constraint_matters :
    (∃ trace, IsExportedTrace constrainedNetlist trace) ∧
      ¬ ∃ trace, IsTrace constrainedNetlist trace :=
  ⟨⟨zeroTrace, zeroTrace_isExportedTrace⟩,
    constrainedNetlist_has_no_trace⟩

/-- A netlist with ordinary outputs but no asserted property. -/
def outputOnlyNetlist : Netlist where
  latchNext _ := none
  initial _ := True
  invarConstraint _ := True
  transitionConstraint _ := True
  assumptions _ := True
  outputs := [fun _ => false]
  properties := []

/-- The output-only case fails the serialization precondition: a legacy reader
will reinterpret the observation as a bad-state property. -/
theorem output_only_serialization_is_ambiguous :
    ¬ NotLegacyOutputOnly outputOnlyNetlist := by
  simp [NotLegacyOutputOnly, outputOnlyNetlist]

end Sanity
end AigerBackend
