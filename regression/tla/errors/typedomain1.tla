---- MODULE typedomain1 ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
====
