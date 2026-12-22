---- MODULE instance_fairness1 ----
EXTENDS Naturals
VARIABLE l
Init == l = 0
Next == l' = l
Spec == Init /\ [][Next]_l
\* I!HSpec contains WF_0(HNext): ENABLED <<$h' = 0 + 1>>_0 is TRUE,
\* and no step changes 0, so the refinement does not hold.  With the
\* substitution copied into ENABLED, ENABLED <<0' = 0 + 1>>_0 would be
\* FALSE, and the WF would hold.
I == INSTANCE instance_fairness1_H WITH h <- 0
Refines == I!HSpec
====
