---- MODULE instance5 ----
EXTENDS Naturals
VARIABLE l
Init == l = 0
Next == l' = l
Spec == Init /\ [][Next]_l
\* a substitution that renames the variables: ENABLED and WF of the
\* instance are those of the copies
I == INSTANCE instance5_base WITH h <- l
Refines == I!HSpec
Inv == I!EnNext
====
