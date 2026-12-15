---- MODULE filter1 ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == \/ x' = x - 1 /\ x' \in 0..3
        \/ x' = x + 1 /\ x' \in 0..3
Spec == Init /\ [][Next]_x
====
