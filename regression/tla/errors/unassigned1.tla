---- MODULE unassigned1 ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 2 /\ x' = x + 1 /\ y' = y
        \/ x = 2 /\ x' = 0
Spec == Init /\ [][Next]_<<x, y>>
====
