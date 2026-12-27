---- MODULE assume1 ----
EXTENDS Naturals
CONSTANT N
ASSUME NPositive == N > 0
VARIABLE x
Init == x = N
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
====
